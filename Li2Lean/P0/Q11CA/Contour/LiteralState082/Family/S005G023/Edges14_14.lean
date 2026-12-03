/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G023.Coordinates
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

def q11EdgeS005G023082E0U : Rat := ((7945009162782040192841 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082E0LogArgument : Rat := ((776591501137792540109882070481702788467651281 : Rat) / 1037505046134888753246295861253029182025000000)
def q11EdgeS005G023082E0AtanArgument : Rat := ((7945009162782040192841 : Rat) / 26710827964350000000000)
theorem q11EdgeS005G023082E0U_exact : q11EdgeS005G023082X = q11EdgeS005G023082E0U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E0U = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7945009162782040192841 : Int) * 32210325147922502045000 = (7945009162782040192841 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082X = q11EdgeS005G023082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G023082E0LogArgument_exact : q11EdgeS005G023082E0U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082E0LogArgument := by
  have hBridge1 : q11EdgeS005G023082E0U = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7945009162782040192841 : Int) * (7945009162782040192841 : Int) * (1037505046134888753246295861253029182025000000 : Int) = (63123170596690575238959570481702788467651281 : Int) * 32210325147922502045000 * 32210325147922502045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E0U * q11EdgeS005G023082E0U) = N3.frac (63123170596690575238959570481702788467651281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0U ^ 2) = (q11EdgeS005G023082E0U * q11EdgeS005G023082E0U) := pow_two q11EdgeS005G023082E0U
  have hBridge8 : (q11EdgeS005G023082E0U ^ 2) = N3.frac (63123170596690575238959570481702788467651281) (1037505046134888753246295861253029182025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5342165592870000000 : Int) * (5342165592870000000 : Int) * (41500201845395550129851834450121167281 : Int) = (28538733221644078594836900000000000000 : Int) * 6442065029584500409 * 6442065029584500409 := by decide +kernel
  have hBridge14 : (q11EdgeS005G023082Y * q11EdgeS005G023082Y) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G023082Y ^ 2) = (q11EdgeS005G023082Y * q11EdgeS005G023082Y) := pow_two q11EdgeS005G023082Y
  have hBridge16 : (q11EdgeS005G023082Y ^ 2) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := hBridge15.trans hBridge14
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((63123170596690575238959570481702788467651281 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 1037505046134888753246295861253029182025000000) * (1037505046134888753246295861253029182025000000 : Int) = (776591501137792540109882070481702788467651281 : Int) * 1037505046134888753246295861253029182025000000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082E0U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (776591501137792540109882070481702788467651281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082E0LogArgument = N3.frac (776591501137792540109882070481702788467651281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (776591501137792540109882070481702788467651281 : Int) * 1037505046134888753246295861253029182025000000 = (776591501137792540109882070481702788467651281 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082E0U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082E0AtanArgument_exact : q11EdgeS005G023082E0U / q11EdgeS005G023082Y = q11EdgeS005G023082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G023082E0U = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7945009162782040192841 : Int) * 6442065029584500409 * (26710827964350000000000 : Int) = (7945009162782040192841 : Int) * 32210325147922502045000 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E0U / q11EdgeS005G023082Y) = N3.frac (7945009162782040192841) (26710827964350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082E0AtanArgument = N3.frac (7945009162782040192841) (26710827964350000000000) := by simp only [q11EdgeS005G023082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7945009162782040192841 : Int) * 26710827964350000000000 = (7945009162782040192841 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082E0U / q11EdgeS005G023082Y) = q11EdgeS005G023082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082E0LogK : Int := 0
def q11EdgeS005G023082E0LogDown : Rat := ((823004561485 : Rat) / 1099511627776)
def q11EdgeS005G023082E0LogUp : Rat := ((411502280743 : Rat) / 549755813888)
def q11EdgeS005G023082E0LogY : Rat := ((-276507066291 : Rat) / 1922516189261)
theorem q11EdgeS005G023082E0LogK_exact : logRed q11EdgeS005G023082E0LogArgument = q11EdgeS005G023082E0LogK := by
  have hBridge1 : q11EdgeS005G023082E0LogArgument = N3.frac (776591501137792540109882070481702788467651281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1037505046134888753246295861253029182025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (347971616705130376012245309991842682217595121 : Int) * 776591501137792540109882070481702788467651281 + (-260463118880337687232391226251557712263712043 : Int) * 1037505046134888753246295861253029182025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082E0LogArgument.num = (776591501137792540109882070481702788467651281 : Int) ∧ q11EdgeS005G023082E0LogArgument.den = (1037505046134888753246295861253029182025000000 : Nat) := N3.canonical hInt2 (347971616705130376012245309991842682217595121) (-260463118880337687232391226251557712263712043) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 776591501137792540109882070481702788467651281 := by decide +kernel
  have hInt6 : (776591501137792540109882070481702788467651281 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 776591501137792540109882070481702788467651281 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hInt9 : (1037505046134888753246295861253029182025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1037505046134888753246295861253029182025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (776591501137792540109882070481702788467651281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (776591501137792540109882070481702788467651281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082E0LogArgument / pow2z (0 : Int)) = N3.frac (776591501137792540109882070481702788467651281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (776591501137792540109882070481702788467651281 : Int) * 3 ≤ (4 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082E0LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1037505046134888753246295861253029182025000000 ≤ (776591501137792540109882070481702788467651281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082E0LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 149 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082E0LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 776591501137792540109882070481702788467651281 : Int) - (Nat.log2 1037505046134888753246295861253029182025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082E0LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G023082E0LogDown_exact : rdn (q11EdgeS005G023082E0LogArgument / pow2z q11EdgeS005G023082E0LogK) = q11EdgeS005G023082E0LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082E0LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G023082E0LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E0LogArgument = N3.frac (776591501137792540109882070481702788467651281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (776591501137792540109882070481702788467651281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (776591501137792540109882070481702788467651281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E0LogArgument / pow2z q11EdgeS005G023082E0LogK) = N3.frac (776591501137792540109882070481702788467651281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1037505046134888753246295861253029182025000000 : Nat) := by decide +kernel
  have hInt17 : (823004561485 : Int) * 1037505046134888753246295861253029182025000000 ≤ (776591501137792540109882070481702788467651281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (776591501137792540109882070481702788467651281 : Int) * 1099511627776 < ((823004561485 : Int)+1) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082E0LogArgument / pow2z q11EdgeS005G023082E0LogK)) = N3.frac (823004561485) 1099511627776 := root129_rdn_cert (823004561485 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082E0LogDown = N3.frac (823004561485) (1099511627776) := by simp only [q11EdgeS005G023082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (823004561485 : Int) * 1099511627776 = (823004561485 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082E0LogArgument / pow2z q11EdgeS005G023082E0LogK)) = q11EdgeS005G023082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082E0LogUp_exact : rup (q11EdgeS005G023082E0LogArgument / pow2z q11EdgeS005G023082E0LogK) = q11EdgeS005G023082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082E0LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G023082E0LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E0LogArgument = N3.frac (776591501137792540109882070481702788467651281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (776591501137792540109882070481702788467651281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (776591501137792540109882070481702788467651281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E0LogArgument / pow2z q11EdgeS005G023082E0LogK) = N3.frac (776591501137792540109882070481702788467651281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1037505046134888753246295861253029182025000000 : Nat) := by decide +kernel
  have hInt17 : ((823004561486 : Int)-1) * 1037505046134888753246295861253029182025000000 < (776591501137792540109882070481702788467651281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (776591501137792540109882070481702788467651281 : Int) * 1099511627776 ≤ (823004561486 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082E0LogArgument / pow2z q11EdgeS005G023082E0LogK)) = N3.frac (823004561486) 1099511627776 := root129_rup_cert (823004561486 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082E0LogUp = N3.frac (411502280743) (549755813888) := by simp only [q11EdgeS005G023082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (823004561486 : Int) * 549755813888 = (411502280743 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082E0LogArgument / pow2z q11EdgeS005G023082E0LogK)) = q11EdgeS005G023082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082E0LogY_exact : logCoordinate q11EdgeS005G023082E0LogDown = q11EdgeS005G023082E0LogY := by
  have hBridge1 : q11EdgeS005G023082E0LogDown = N3.frac (823004561485) (1099511627776) := by simp only [q11EdgeS005G023082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((823004561485 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-276507066291 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082E0LogDown - (1 : Rat)) = N3.frac (-276507066291) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((823004561485 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1922516189261 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082E0LogDown + (1 : Rat)) = N3.frac (1922516189261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-276507066291 : Int) * 1099511627776 * (1922516189261 : Int) = (-276507066291 : Int) * 1099511627776 * (1922516189261 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082E0LogDown - (1 : Rat)) / (q11EdgeS005G023082E0LogDown + (1 : Rat))) = N3.frac (-276507066291) (1922516189261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082E0LogDown = ((q11EdgeS005G023082E0LogDown - (1 : Rat)) / (q11EdgeS005G023082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082E0LogDown = N3.frac (-276507066291) (1922516189261) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-276507066291 : Int) * 1922516189261 = (-276507066291 : Int) * 1922516189261 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082E0LogDown = q11EdgeS005G023082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082E0LogH0 : Rat := ((267413021623406921387076213685408654644596060392113952966940378504385075714782922166804215573533478582161778097436143445484652 : Rat) / 265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385)
def q11EdgeS005G023082E0LogH1 : Rat := ((72754152243609071572711769929521475632827649894252466426818864596768092766838477562410757743507299521 : Rat) / 215547023105695260924008218539679775933579352218273675040149501741739413948252211616311093348865827555)
def q11EdgeS005G023082E0LogH2 : Rat := ((3946246532369725572221286184872539869436839827186234526847159216477017446752 : Rat) / 19439306317333627868593126387949619438301283041588111468036385827809684780985)
def q11EdgeS005G023082E0LogH3 : Rat := ((152728755021487497819970736436196084611097190421031 : Rat) / 1051891020310200990520395132750470312717126795411357)
def q11EdgeS005G023082E0LogH4 : Rat := ((41344858897056708105457460 : Rat) / 365910781299093080000885979)
def q11EdgeS005G023082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082E0LogP1 : Rat := ((76456157708855468496681 : Rat) / 3696068497970637171726121)
def q11EdgeS005G023082E0LogP2 : Rat := ((5845544051601379481857668247483109650108015761 : Rat) / 13660922341690921954810326399356757308014633706641)
def q11EdgeS005G023082E0LogP3 : Rat := ((446927837903297038397371202334723183643801555932282623940330524189241 : Rat) / 50491704720347085372969159449219790748834501406722367449445157994310869561)
def q11EdgeS005G023082E0LogP4 : Rat := ((34170385259212271106494767386812372209157944976292424469247245492797971346994054704624409121 : Rat) / 186620799225710182618188933800588550591843594994176342026103464711462696059092823910226054847502881)
def q11EdgeS005G023082E0LogP5 : Rat := ((2612536364350683547675724522472642660140765369866979696436201793987709555905666671795802697247899373437479774627401 : Rat) / 689763257084250483172916700891358005262015332290876677889295316722700260483867793327937589222197053819028143000113290454601)
def q11EdgeS005G023082E0LogP6 : Rat := ((199744492292915752894831655468556269188168160815794680003165059979489075301950514987680445386407412023270685179952590440298753420380156081 : Rat) / 2549412245566720142729300205409336158261537460754955571690942196503137239181041504623325275402937846572992267446176969887401515954437481151956332721)
theorem q11EdgeS005G023082E0LogH6_exact : hsum (q11EdgeS005G023082E0LogY ^ 2) 6 0 = q11EdgeS005G023082E0LogH6 := by
  have hBridge1 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge8 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082E0LogH5_exact : hsum (q11EdgeS005G023082E0LogY ^ 2) 5 1 = q11EdgeS005G023082E0LogH5 := by
  have hBridge1 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge8 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76456157708855468496681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3696068497970637171726121 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH6)) = q11EdgeS005G023082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082E0LogY ^ 2) 5 0 q11EdgeS005G023082E0LogH6 q11EdgeS005G023082E0LogH5 q11EdgeS005G023082E0LogH6_exact hBridge32
theorem q11EdgeS005G023082E0LogH4_exact : hsum (q11EdgeS005G023082E0LogY ^ 2) 4 2 = q11EdgeS005G023082E0LogH4 := by
  have hBridge1 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge8 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E0LogH4 = N3.frac (41344858897056708105457460) (365910781299093080000885979) := by simp only [q11EdgeS005G023082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40656753477677008888987331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76456157708855468496681 : Int) * (1 : Int) * (40656753477677008888987331 : Int) = (76456157708855468496681 : Int) * 3696068497970637171726121 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH5) = N3.frac (76456157708855468496681) (40656753477677008888987331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40656753477677008888987331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (365910781299093080000885979 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40656753477677008888987331 + (76456157708855468496681 : Int) * 9) * (365910781299093080000885979 : Int) = (41344858897056708105457460 : Int) * 9 * 40656753477677008888987331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH5)) = N3.frac (41344858897056708105457460) (365910781299093080000885979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365910781299093080000885979 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (365910781299093080000885979 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41344858897056708105457460 : Int) * 365910781299093080000885979 = (41344858897056708105457460 : Int) * 365910781299093080000885979 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH5)) = q11EdgeS005G023082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082E0LogY ^ 2) 4 1 q11EdgeS005G023082E0LogH5 q11EdgeS005G023082E0LogH4 q11EdgeS005G023082E0LogH5_exact hBridge32
theorem q11EdgeS005G023082E0LogH3_exact : hsum (q11EdgeS005G023082E0LogY ^ 2) 3 3 = q11EdgeS005G023082E0LogH3 := by
  have hBridge1 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge8 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E0LogH3 = N3.frac (152728755021487497819970736436196084611097190421031) (1051891020310200990520395132750470312717126795411357) := by simp only [q11EdgeS005G023082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082E0LogH4 = N3.frac (41344858897056708105457460) (365910781299093080000885979) := by simp only [q11EdgeS005G023082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (365910781299093080000885979 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (150270145758600141502913590392924330388160970773051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76456157708855468496681 : Int) * (41344858897056708105457460 : Int) * (150270145758600141502913590392924330388160970773051 : Int) = (351229894698193759579592291895964888990888521140 : Int) * 3696068497970637171726121 * 365910781299093080000885979 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH4) = N3.frac (351229894698193759579592291895964888990888521140) (150270145758600141502913590392924330388160970773051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (150270145758600141502913590392924330388160970773051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1051891020310200990520395132750470312717126795411357 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 150270145758600141502913590392924330388160970773051 + (351229894698193759579592291895964888990888521140 : Int) * 7) * (1051891020310200990520395132750470312717126795411357 : Int) = (152728755021487497819970736436196084611097190421031 : Int) * 7 * 150270145758600141502913590392924330388160970773051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH4)) = N3.frac (152728755021487497819970736436196084611097190421031) (1051891020310200990520395132750470312717126795411357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1051891020310200990520395132750470312717126795411357 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1051891020310200990520395132750470312717126795411357 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (152728755021487497819970736436196084611097190421031 : Int) * 1051891020310200990520395132750470312717126795411357 = (152728755021487497819970736436196084611097190421031 : Int) * 1051891020310200990520395132750470312717126795411357 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH4)) = q11EdgeS005G023082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082E0LogY ^ 2) 3 2 q11EdgeS005G023082E0LogH4 q11EdgeS005G023082E0LogH3 q11EdgeS005G023082E0LogH4_exact hBridge32
theorem q11EdgeS005G023082E0LogH2_exact : hsum (q11EdgeS005G023082E0LogY ^ 2) 2 4 = q11EdgeS005G023082E0LogH2 := by
  have hBridge1 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge8 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E0LogH2 = N3.frac (3946246532369725572221286184872539869436839827186234526847159216477017446752) (19439306317333627868593126387949619438301283041588111468036385827809684780985) := by simp only [q11EdgeS005G023082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082E0LogH3 = N3.frac (152728755021487497819970736436196084611097190421031) (1051891020310200990520395132750470312717126795411357) := by simp only [q11EdgeS005G023082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1051891020310200990520395132750470312717126795411357 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3887861263466725573718625277589923887660256608317622293607277165561936956197 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76456157708855468496681 : Int) * (152728755021487497819970736436196084611097190421031 : Int) * (3887861263466725573718625277589923887660256608317622293607277165561936956197 : Int) = (11677053780599999700532181456523196355316643773722446647976410183016098111 : Int) * 3696068497970637171726121 * 1051891020310200990520395132750470312717126795411357 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH3) = N3.frac (11677053780599999700532181456523196355316643773722446647976410183016098111) (3887861263466725573718625277589923887660256608317622293607277165561936956197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3887861263466725573718625277589923887660256608317622293607277165561936956197 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19439306317333627868593126387949619438301283041588111468036385827809684780985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3887861263466725573718625277589923887660256608317622293607277165561936956197 + (11677053780599999700532181456523196355316643773722446647976410183016098111 : Int) * 5) * (19439306317333627868593126387949619438301283041588111468036385827809684780985 : Int) = (3946246532369725572221286184872539869436839827186234526847159216477017446752 : Int) * 5 * 3887861263466725573718625277589923887660256608317622293607277165561936956197 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH3)) = N3.frac (3946246532369725572221286184872539869436839827186234526847159216477017446752) (19439306317333627868593126387949619438301283041588111468036385827809684780985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19439306317333627868593126387949619438301283041588111468036385827809684780985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19439306317333627868593126387949619438301283041588111468036385827809684780985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3946246532369725572221286184872539869436839827186234526847159216477017446752 : Int) * 19439306317333627868593126387949619438301283041588111468036385827809684780985 = (3946246532369725572221286184872539869436839827186234526847159216477017446752 : Int) * 19439306317333627868593126387949619438301283041588111468036385827809684780985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH3)) = q11EdgeS005G023082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082E0LogY ^ 2) 2 3 q11EdgeS005G023082E0LogH3 q11EdgeS005G023082E0LogH2 q11EdgeS005G023082E0LogH3_exact hBridge32
theorem q11EdgeS005G023082E0LogH1_exact : hsum (q11EdgeS005G023082E0LogY ^ 2) 1 5 = q11EdgeS005G023082E0LogH1 := by
  have hBridge1 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge8 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E0LogH1 = N3.frac (72754152243609071572711769929521475632827649894252466426818864596768092766838477562410757743507299521) (215547023105695260924008218539679775933579352218273675040149501741739413948252211616311093348865827555) := by simp only [q11EdgeS005G023082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082E0LogH2 = N3.frac (3946246532369725572221286184872539869436839827186234526847159216477017446752) (19439306317333627868593126387949619438301283041588111468036385827809684780985) := by simp only [q11EdgeS005G023082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19439306317333627868593126387949619438301283041588111468036385827809684780985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71849007701898420308002739513226591977859784072757891680049833913913137982750737205437031116288609185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76456157708855468496681 : Int) * (3946246532369725572221286184872539869436839827186234526847159216477017446752 : Int) * (71849007701898420308002739513226591977859784072757891680049833913913137982750737205437031116288609185 : Int) = (301714847236883754903010138764961218322621940498191582256343560951651594695913452324575542406230112 : Int) * 3696068497970637171726121 * 19439306317333627868593126387949619438301283041588111468036385827809684780985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH2) = N3.frac (301714847236883754903010138764961218322621940498191582256343560951651594695913452324575542406230112) (71849007701898420308002739513226591977859784072757891680049833913913137982750737205437031116288609185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71849007701898420308002739513226591977859784072757891680049833913913137982750737205437031116288609185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (215547023105695260924008218539679775933579352218273675040149501741739413948252211616311093348865827555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71849007701898420308002739513226591977859784072757891680049833913913137982750737205437031116288609185 + (301714847236883754903010138764961218322621940498191582256343560951651594695913452324575542406230112 : Int) * 3) * (215547023105695260924008218539679775933579352218273675040149501741739413948252211616311093348865827555 : Int) = (72754152243609071572711769929521475632827649894252466426818864596768092766838477562410757743507299521 : Int) * 3 * 71849007701898420308002739513226591977859784072757891680049833913913137982750737205437031116288609185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH2)) = N3.frac (72754152243609071572711769929521475632827649894252466426818864596768092766838477562410757743507299521) (215547023105695260924008218539679775933579352218273675040149501741739413948252211616311093348865827555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (215547023105695260924008218539679775933579352218273675040149501741739413948252211616311093348865827555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (215547023105695260924008218539679775933579352218273675040149501741739413948252211616311093348865827555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72754152243609071572711769929521475632827649894252466426818864596768092766838477562410757743507299521 : Int) * 215547023105695260924008218539679775933579352218273675040149501741739413948252211616311093348865827555 = (72754152243609071572711769929521475632827649894252466426818864596768092766838477562410757743507299521 : Int) * 215547023105695260924008218539679775933579352218273675040149501741739413948252211616311093348865827555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH2)) = q11EdgeS005G023082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082E0LogY ^ 2) 1 4 q11EdgeS005G023082E0LogH2 q11EdgeS005G023082E0LogH1 q11EdgeS005G023082E0LogH2_exact hBridge32
theorem q11EdgeS005G023082E0LogH0_exact : hsum (q11EdgeS005G023082E0LogY ^ 2) 0 6 = q11EdgeS005G023082E0LogH0 := by
  have hBridge1 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge8 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E0LogH0 = N3.frac (267413021623406921387076213685408654644596060392113952966940378504385075714782922166804215573533478582161778097436143445484652) (265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385) := by simp only [q11EdgeS005G023082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082E0LogH1 = N3.frac (72754152243609071572711769929521475632827649894252466426818864596768092766838477562410757743507299521) (215547023105695260924008218539679775933579352218273675040149501741739413948252211616311093348865827555) := by simp only [q11EdgeS005G023082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (215547023105695260924008218539679775933579352218273675040149501741739413948252211616311093348865827555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76456157708855468496681 : Int) * (72754152243609071572711769929521475632827649894252466426818864596768092766838477562410757743507299521 : Int) * (265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 : Int) = (1854167645970485365503283842235822618720157460126431979561681566145475428493821735548243722987612861835943042392526620463267 : Int) * 3696068497970637171726121 * 215547023105695260924008218539679775933579352218273675040149501741739413948252211616311093348865827555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH1) = N3.frac (1854167645970485365503283842235822618720157460126431979561681566145475428493821735548243722987612861835943042392526620463267) (265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 + (1854167645970485365503283842235822618720157460126431979561681566145475428493821735548243722987612861835943042392526620463267 : Int) * 1) * (265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 : Int) = (267413021623406921387076213685408654644596060392113952966940378504385075714782922166804215573533478582161778097436143445484652 : Int) * 1 * 265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH1)) = N3.frac (267413021623406921387076213685408654644596060392113952966940378504385075714782922166804215573533478582161778097436143445484652) (265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (267413021623406921387076213685408654644596060392113952966940378504385075714782922166804215573533478582161778097436143445484652 : Int) * 265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 = (267413021623406921387076213685408654644596060392113952966940378504385075714782922166804215573533478582161778097436143445484652 : Int) * 265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082E0LogY ^ 2) * q11EdgeS005G023082E0LogH1)) = q11EdgeS005G023082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082E0LogY ^ 2) 0 5 q11EdgeS005G023082E0LogH1 q11EdgeS005G023082E0LogH0 q11EdgeS005G023082E0LogH1_exact hBridge32
theorem q11EdgeS005G023082E0LogP0_exact : (q11EdgeS005G023082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082E0LogP0 := by
  have hBridge1 : q11EdgeS005G023082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082E0LogP1_exact : (q11EdgeS005G023082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082E0LogP1 := by
  have hBridge1 : q11EdgeS005G023082E0LogP1 = N3.frac (76456157708855468496681) (3696068497970637171726121) := by simp only [q11EdgeS005G023082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge10 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (76456157708855468496681 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1 * 3696068497970637171726121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E0LogP0 * (q11EdgeS005G023082E0LogY ^ 2)) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76456157708855468496681 : Int) * 3696068497970637171726121 = (76456157708855468496681 : Int) * 3696068497970637171726121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082E0LogP0 * (q11EdgeS005G023082E0LogY ^ 2)) = q11EdgeS005G023082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E0LogY ^ 2) 0 q11EdgeS005G023082E0LogP0 q11EdgeS005G023082E0LogP1 q11EdgeS005G023082E0LogP0_exact hBridge19
theorem q11EdgeS005G023082E0LogP2_exact : (q11EdgeS005G023082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082E0LogP2 := by
  have hBridge1 : q11EdgeS005G023082E0LogP2 = N3.frac (5845544051601379481857668247483109650108015761) (13660922341690921954810326399356757308014633706641) := by simp only [q11EdgeS005G023082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E0LogP1 = N3.frac (76456157708855468496681) (3696068497970637171726121) := by simp only [q11EdgeS005G023082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge10 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge9.trans hBridge8
  have hInt11 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13660922341690921954810326399356757308014633706641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (76456157708855468496681 : Int) * (76456157708855468496681 : Int) * (13660922341690921954810326399356757308014633706641 : Int) = (5845544051601379481857668247483109650108015761 : Int) * 3696068497970637171726121 * 3696068497970637171726121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E0LogP1 * (q11EdgeS005G023082E0LogY ^ 2)) = N3.frac (5845544051601379481857668247483109650108015761) (13660922341690921954810326399356757308014633706641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13660922341690921954810326399356757308014633706641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13660922341690921954810326399356757308014633706641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5845544051601379481857668247483109650108015761 : Int) * 13660922341690921954810326399356757308014633706641 = (5845544051601379481857668247483109650108015761 : Int) * 13660922341690921954810326399356757308014633706641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082E0LogP1 * (q11EdgeS005G023082E0LogY ^ 2)) = q11EdgeS005G023082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E0LogY ^ 2) 1 q11EdgeS005G023082E0LogP1 q11EdgeS005G023082E0LogP2 q11EdgeS005G023082E0LogP1_exact hBridge19
theorem q11EdgeS005G023082E0LogP3_exact : (q11EdgeS005G023082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082E0LogP3 := by
  have hBridge1 : q11EdgeS005G023082E0LogP3 = N3.frac (446927837903297038397371202334723183643801555932282623940330524189241) (50491704720347085372969159449219790748834501406722367449445157994310869561) := by simp only [q11EdgeS005G023082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E0LogP2 = N3.frac (5845544051601379481857668247483109650108015761) (13660922341690921954810326399356757308014633706641) := by simp only [q11EdgeS005G023082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge10 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge9.trans hBridge8
  have hInt11 : (13660922341690921954810326399356757308014633706641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (50491704720347085372969159449219790748834501406722367449445157994310869561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5845544051601379481857668247483109650108015761 : Int) * (76456157708855468496681 : Int) * (50491704720347085372969159449219790748834501406722367449445157994310869561 : Int) = (446927837903297038397371202334723183643801555932282623940330524189241 : Int) * 13660922341690921954810326399356757308014633706641 * 3696068497970637171726121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E0LogP2 * (q11EdgeS005G023082E0LogY ^ 2)) = N3.frac (446927837903297038397371202334723183643801555932282623940330524189241) (50491704720347085372969159449219790748834501406722367449445157994310869561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50491704720347085372969159449219790748834501406722367449445157994310869561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (50491704720347085372969159449219790748834501406722367449445157994310869561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (446927837903297038397371202334723183643801555932282623940330524189241 : Int) * 50491704720347085372969159449219790748834501406722367449445157994310869561 = (446927837903297038397371202334723183643801555932282623940330524189241 : Int) * 50491704720347085372969159449219790748834501406722367449445157994310869561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082E0LogP2 * (q11EdgeS005G023082E0LogY ^ 2)) = q11EdgeS005G023082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E0LogY ^ 2) 2 q11EdgeS005G023082E0LogP2 q11EdgeS005G023082E0LogP3 q11EdgeS005G023082E0LogP2_exact hBridge19
theorem q11EdgeS005G023082E0LogP4_exact : (q11EdgeS005G023082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082E0LogP4 := by
  have hBridge1 : q11EdgeS005G023082E0LogP4 = N3.frac (34170385259212271106494767386812372209157944976292424469247245492797971346994054704624409121) (186620799225710182618188933800588550591843594994176342026103464711462696059092823910226054847502881) := by simp only [q11EdgeS005G023082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E0LogP3 = N3.frac (446927837903297038397371202334723183643801555932282623940330524189241) (50491704720347085372969159449219790748834501406722367449445157994310869561) := by simp only [q11EdgeS005G023082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge10 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge9.trans hBridge8
  have hInt11 : (50491704720347085372969159449219790748834501406722367449445157994310869561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (186620799225710182618188933800588550591843594994176342026103464711462696059092823910226054847502881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (446927837903297038397371202334723183643801555932282623940330524189241 : Int) * (76456157708855468496681 : Int) * (186620799225710182618188933800588550591843594994176342026103464711462696059092823910226054847502881 : Int) = (34170385259212271106494767386812372209157944976292424469247245492797971346994054704624409121 : Int) * 50491704720347085372969159449219790748834501406722367449445157994310869561 * 3696068497970637171726121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E0LogP3 * (q11EdgeS005G023082E0LogY ^ 2)) = N3.frac (34170385259212271106494767386812372209157944976292424469247245492797971346994054704624409121) (186620799225710182618188933800588550591843594994176342026103464711462696059092823910226054847502881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186620799225710182618188933800588550591843594994176342026103464711462696059092823910226054847502881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (186620799225710182618188933800588550591843594994176342026103464711462696059092823910226054847502881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34170385259212271106494767386812372209157944976292424469247245492797971346994054704624409121 : Int) * 186620799225710182618188933800588550591843594994176342026103464711462696059092823910226054847502881 = (34170385259212271106494767386812372209157944976292424469247245492797971346994054704624409121 : Int) * 186620799225710182618188933800588550591843594994176342026103464711462696059092823910226054847502881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082E0LogP3 * (q11EdgeS005G023082E0LogY ^ 2)) = q11EdgeS005G023082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E0LogY ^ 2) 3 q11EdgeS005G023082E0LogP3 q11EdgeS005G023082E0LogP4 q11EdgeS005G023082E0LogP3_exact hBridge19
theorem q11EdgeS005G023082E0LogP5_exact : (q11EdgeS005G023082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082E0LogP5 := by
  have hBridge1 : q11EdgeS005G023082E0LogP5 = N3.frac (2612536364350683547675724522472642660140765369866979696436201793987709555905666671795802697247899373437479774627401) (689763257084250483172916700891358005262015332290876677889295316722700260483867793327937589222197053819028143000113290454601) := by simp only [q11EdgeS005G023082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E0LogP4 = N3.frac (34170385259212271106494767386812372209157944976292424469247245492797971346994054704624409121) (186620799225710182618188933800588550591843594994176342026103464711462696059092823910226054847502881) := by simp only [q11EdgeS005G023082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge10 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge9.trans hBridge8
  have hInt11 : (186620799225710182618188933800588550591843594994176342026103464711462696059092823910226054847502881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (689763257084250483172916700891358005262015332290876677889295316722700260483867793327937589222197053819028143000113290454601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34170385259212271106494767386812372209157944976292424469247245492797971346994054704624409121 : Int) * (76456157708855468496681 : Int) * (689763257084250483172916700891358005262015332290876677889295316722700260483867793327937589222197053819028143000113290454601 : Int) = (2612536364350683547675724522472642660140765369866979696436201793987709555905666671795802697247899373437479774627401 : Int) * 186620799225710182618188933800588550591843594994176342026103464711462696059092823910226054847502881 * 3696068497970637171726121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E0LogP4 * (q11EdgeS005G023082E0LogY ^ 2)) = N3.frac (2612536364350683547675724522472642660140765369866979696436201793987709555905666671795802697247899373437479774627401) (689763257084250483172916700891358005262015332290876677889295316722700260483867793327937589222197053819028143000113290454601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (689763257084250483172916700891358005262015332290876677889295316722700260483867793327937589222197053819028143000113290454601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (689763257084250483172916700891358005262015332290876677889295316722700260483867793327937589222197053819028143000113290454601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2612536364350683547675724522472642660140765369866979696436201793987709555905666671795802697247899373437479774627401 : Int) * 689763257084250483172916700891358005262015332290876677889295316722700260483867793327937589222197053819028143000113290454601 = (2612536364350683547675724522472642660140765369866979696436201793987709555905666671795802697247899373437479774627401 : Int) * 689763257084250483172916700891358005262015332290876677889295316722700260483867793327937589222197053819028143000113290454601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082E0LogP4 * (q11EdgeS005G023082E0LogY ^ 2)) = q11EdgeS005G023082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E0LogY ^ 2) 4 q11EdgeS005G023082E0LogP4 q11EdgeS005G023082E0LogP5 q11EdgeS005G023082E0LogP4_exact hBridge19
theorem q11EdgeS005G023082E0LogP6_exact : (q11EdgeS005G023082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082E0LogP6 := by
  have hBridge1 : q11EdgeS005G023082E0LogP6 = N3.frac (199744492292915752894831655468556269188168160815794680003165059979489075301950514987680445386407412023270685179952590440298753420380156081) (2549412245566720142729300205409336158261537460754955571690942196503137239181041504623325275402937846572992267446176969887401515954437481151956332721) := by simp only [q11EdgeS005G023082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E0LogP5 = N3.frac (2612536364350683547675724522472642660140765369866979696436201793987709555905666671795802697247899373437479774627401) (689763257084250483172916700891358005262015332290876677889295316722700260483867793327937589222197053819028143000113290454601) := by simp only [q11EdgeS005G023082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge10 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge9.trans hBridge8
  have hInt11 : (689763257084250483172916700891358005262015332290876677889295316722700260483867793327937589222197053819028143000113290454601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2549412245566720142729300205409336158261537460754955571690942196503137239181041504623325275402937846572992267446176969887401515954437481151956332721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2612536364350683547675724522472642660140765369866979696436201793987709555905666671795802697247899373437479774627401 : Int) * (76456157708855468496681 : Int) * (2549412245566720142729300205409336158261537460754955571690942196503137239181041504623325275402937846572992267446176969887401515954437481151956332721 : Int) = (199744492292915752894831655468556269188168160815794680003165059979489075301950514987680445386407412023270685179952590440298753420380156081 : Int) * 689763257084250483172916700891358005262015332290876677889295316722700260483867793327937589222197053819028143000113290454601 * 3696068497970637171726121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E0LogP5 * (q11EdgeS005G023082E0LogY ^ 2)) = N3.frac (199744492292915752894831655468556269188168160815794680003165059979489075301950514987680445386407412023270685179952590440298753420380156081) (2549412245566720142729300205409336158261537460754955571690942196503137239181041504623325275402937846572992267446176969887401515954437481151956332721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2549412245566720142729300205409336158261537460754955571690942196503137239181041504623325275402937846572992267446176969887401515954437481151956332721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2549412245566720142729300205409336158261537460754955571690942196503137239181041504623325275402937846572992267446176969887401515954437481151956332721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (199744492292915752894831655468556269188168160815794680003165059979489075301950514987680445386407412023270685179952590440298753420380156081 : Int) * 2549412245566720142729300205409336158261537460754955571690942196503137239181041504623325275402937846572992267446176969887401515954437481151956332721 = (199744492292915752894831655468556269188168160815794680003165059979489075301950514987680445386407412023270685179952590440298753420380156081 : Int) * 2549412245566720142729300205409336158261537460754955571690942196503137239181041504623325275402937846572992267446176969887401515954437481151956332721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082E0LogP5 * (q11EdgeS005G023082E0LogY ^ 2)) = q11EdgeS005G023082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E0LogY ^ 2) 5 q11EdgeS005G023082E0LogP5 q11EdgeS005G023082E0LogP6 q11EdgeS005G023082E0LogP5_exact hBridge19
def q11EdgeS005G023082E0LogPositive : QI := ⟨((-318484144809 : Rat) / 1099511627776), ((-79621036189 : Rat) / 274877906944)⟩
theorem q11EdgeS005G023082E0LogPositive_exact : logPos q11EdgeS005G023082E0LogArgument q11EdgeS005G023082E0LogK = q11EdgeS005G023082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082E0LogArgument q11EdgeS005G023082E0LogK q11EdgeS005G023082E0LogDown q11EdgeS005G023082E0LogUp q11EdgeS005G023082E0LogY q11EdgeS005G023082E0LogH0 q11EdgeS005G023082E0LogP6 q11EdgeS005G023082E0LogPositive
    q11EdgeS005G023082E0LogDown_exact q11EdgeS005G023082E0LogUp_exact q11EdgeS005G023082E0LogY_exact q11EdgeS005G023082E0LogH0_exact q11EdgeS005G023082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082E0LogDown = N3.frac (823004561485) (1099511627776) := by simp only [q11EdgeS005G023082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082E0LogUp = N3.frac (411502280743) (549755813888) := by simp only [q11EdgeS005G023082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082E0LogY = N3.frac (-276507066291) (1922516189261) := by simp only [q11EdgeS005G023082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082E0LogH0 = N3.frac (267413021623406921387076213685408654644596060392113952966940378504385075714782922166804215573533478582161778097436143445484652) (265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385) := by simp only [q11EdgeS005G023082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082E0LogP6 = N3.frac (199744492292915752894831655468556269188168160815794680003165059979489075301950514987680445386407412023270685179952590440298753420380156081) (2549412245566720142729300205409336158261537460754955571690942196503137239181041504623325275402937846572992267446176969887401515954437481151956332721) := by simp only [q11EdgeS005G023082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (823004561485 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1922516189261 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-276507066291 : Int) * 1 < (0 : Int) * 1922516189261 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G023082E0LogY) = N3.frac (276507066291) (1922516189261) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-276507066291) (1922516189261))
  have hInt18 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-276507066291 : Int) * (267413021623406921387076213685408654644596060392113952966940378504385075714782922166804215573533478582161778097436143445484652 : Int) * (510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485 : Int) = (-73941590097099994049244508288180572289238447915759692246655839370556635564858535668251226595209276147425635466474207572820009815187065732 : Int) * 1922516189261 * 265558853977436436021572929843172832025875902931987520987378696938239600286289100431255971850545865720325835055043616825021385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogH0) = N3.frac (-73941590097099994049244508288180572289238447915759692246655839370556635564858535668251226595209276147425635466474207572820009815187065732) (510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-73941590097099994049244508288180572289238447915759692246655839370556635564858535668251226595209276147425635466474207572820009815187065732 : Int) * (510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485 : Int) = (-147883180194199988098489016576361144578476895831519384493311678741113271129717071336502453190418552294851270932948415145640019630374131464 : Int) * 1 * 510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogH0)) = N3.frac (-147883180194199988098489016576361144578476895831519384493311678741113271129717071336502453190418552294851270932948415145640019630374131464) (510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2549412245566720142729300205409336158261537460754955571690942196503137239181041504623325275402937846572992267446176969887401515954437481151956332721 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4901286315202259550122384246792821489612708601637615525808629881651836444901636213945513021681719405077542582292643892570947110706159639567126601257853523109181 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (276507066291 : Int) * (199744492292915752894831655468556269188168160815794680003165059979489075301950514987680445386407412023270685179952590440298753420380156081 : Int) * (4901286315202259550122384246792821489612708601637615525808629881651836444901636213945513021681719405077542582292643892570947110706159639567126601257853523109181 : Int) = (55230763571699394675369391709929360990476454395548488223480293329563576844826721889300145960783759386652257781690142189112860289853718807909993765571 : Int) * 1922516189261 * 2549412245566720142729300205409336158261537460754955571690942196503137239181041504623325275402937846572992267446176969887401515954437481151956332721 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G023082E0LogY) * q11EdgeS005G023082E0LogP6) = N3.frac (55230763571699394675369391709929360990476454395548488223480293329563576844826721889300145960783759386652257781690142189112860289853718807909993765571) (4901286315202259550122384246792821489612708601637615525808629881651836444901636213945513021681719405077542582292643892570947110706159639567126601257853523109181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1922516189261 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-276507066291 : Int) * (-276507066291 : Int) * (3696068497970637171726121 : Int) = (76456157708855468496681 : Int) * 1922516189261 * 1922516189261 := by decide +kernel
  have hBridge37 : (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) = N3.frac (76456157708855468496681) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G023082E0LogY ^ 2) = (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogY) := pow_two q11EdgeS005G023082E0LogY
  have hBridge39 : (q11EdgeS005G023082E0LogY ^ 2) = N3.frac (76456157708855468496681) (3696068497970637171726121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3696068497970637171726121 - (76456157708855468496681 : Int) * 1) * (3696068497970637171726121 : Int) = (3619612340261781703229440 : Int) * 1 * 3696068497970637171726121 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G023082E0LogY ^ 2)) = N3.frac (3619612340261781703229440) (3696068497970637171726121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4901286315202259550122384246792821489612708601637615525808629881651836444901636213945513021681719405077542582292643892570947110706159639567126601257853523109181 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3696068497970637171726121 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4799899254952399413207441865098350611693653156232100947834445405310904559103821894080221387867391917402439654253650805207156095050014465594902982417165676707840 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3619612340261781703229440 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (55230763571699394675369391709929360990476454395548488223480293329563576844826721889300145960783759386652257781690142189112860289853718807909993765571 : Int) * 3696068497970637171726121 * (4799899254952399413207441865098350611693653156232100947834445405310904559103821894080221387867391917402439654253650805207156095050014465594902982417165676707840 : Int) = (55230763571699394675369391709929360990476454395548488223480293329563576844826721889300145960783759386652257781690142189112860289853718807909993765571 : Int) * 4901286315202259550122384246792821489612708601637615525808629881651836444901636213945513021681719405077542582292643892570947110706159639567126601257853523109181 * (3619612340261781703229440 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G023082E0LogY) * q11EdgeS005G023082E0LogP6) / ((1 : Rat) - (q11EdgeS005G023082E0LogY ^ 2))) = N3.frac (55230763571699394675369391709929360990476454395548488223480293329563576844826721889300145960783759386652257781690142189112860289853718807909993765571) (4799899254952399413207441865098350611693653156232100947834445405310904559103821894080221387867391917402439654253650805207156095050014465594902982417165676707840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4799899254952399413207441865098350611693653156232100947834445405310904559103821894080221387867391917402439654253650805207156095050014465594902982417165676707840 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2399949627476199706603720932549175305846826578116050473917222702655452279551910947040110693933695958701219827126825402603578047525007232797451491208582838353920 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (55230763571699394675369391709929360990476454395548488223480293329563576844826721889300145960783759386652257781690142189112860289853718807909993765571 : Int) * (2399949627476199706603720932549175305846826578116050473917222702655452279551910947040110693933695958701219827126825402603578047525007232797451491208582838353920 : Int) = (55230763571699394675369391709929360990476454395548488223480293329563576844826721889300145960783759386652257781690142189112860289853718807909993765571 : Int) * 1 * 4799899254952399413207441865098350611693653156232100947834445405310904559103821894080221387867391917402439654253650805207156095050014465594902982417165676707840 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G023082E0LogY) * q11EdgeS005G023082E0LogP6) / ((1 : Rat) - (q11EdgeS005G023082E0LogY ^ 2)))) = N3.frac (55230763571699394675369391709929360990476454395548488223480293329563576844826721889300145960783759386652257781690142189112860289853718807909993765571) (2399949627476199706603720932549175305846826578116050473917222702655452279551910947040110693933695958701219827126825402603578047525007232797451491208582838353920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G023082E0LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G023082E0LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G023082E0LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G023082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((411502280743 : Int) * 1099511627776 - (823004561485 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G023082E0LogUp - q11EdgeS005G023082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (823004561485 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (823004561485 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (823004561485 : Int) = (1 : Int) * 1099511627776 * (823004561485 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082E0LogUp - q11EdgeS005G023082E0LogDown) / q11EdgeS005G023082E0LogDown) = N3.frac (1) (823004561485) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2399949627476199706603720932549175305846826578116050473917222702655452279551910947040110693933695958701219827126825402603578047525007232797451491208582838353920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-147883180194199988098489016576361144578476895831519384493311678741113271129717071336502453190418552294851270932948415145640019630374131464 : Int) * 2399949627476199706603720932549175305846826578116050473917222702655452279551910947040110693933695958701219827126825402603578047525007232797451491208582838353920 - (55230763571699394675369391709929360990476454395548488223480293329563576844826721889300145960783759386652257781690142189112860289853718807909993765571 : Int) * 510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485) * (184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 : Int) = (-53527978399061067208957637412505521458489704845339219489478242029928381833143656609138024563371685714849514822385599101157523226839366922187244600787553911458983 : Int) * 510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485 * 2399949627476199706603720932549175305846826578116050473917222702655452279551910947040110693933695958701219827126825402603578047525007232797451491208582838353920 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082E0LogY) * q11EdgeS005G023082E0LogP6) / ((1 : Rat) - (q11EdgeS005G023082E0LogY ^ 2))))) = N3.frac (-53527978399061067208957637412505521458489704845339219489478242029928381833143656609138024563371685714849514822385599101157523226839366922187244600787553911458983) (184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G023082E0LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-53527978399061067208957637412505521458489704845339219489478242029928381833143656609138024563371685714849514822385599101157523226839366922187244600787553911458983 : Int) * 1 + (0 : Int) * 184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840) * (184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 : Int) = (-53527978399061067208957637412505521458489704845339219489478242029928381833143656609138024563371685714849514822385599101157523226839366922187244600787553911458983 : Int) * 184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082E0LogY) * q11EdgeS005G023082E0LogP6) / ((1 : Rat) - (q11EdgeS005G023082E0LogY ^ 2))))) + ((q11EdgeS005G023082E0LogK : Rat) * L2.lo)) = N3.frac (-53527978399061067208957637412505521458489704845339219489478242029928381833143656609138024563371685714849514822385599101157523226839366922187244600787553911458983) (184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2399949627476199706603720932549175305846826578116050473917222702655452279551910947040110693933695958701219827126825402603578047525007232797451491208582838353920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-147883180194199988098489016576361144578476895831519384493311678741113271129717071336502453190418552294851270932948415145640019630374131464 : Int) * 2399949627476199706603720932549175305846826578116050473917222702655452279551910947040110693933695958701219827126825402603578047525007232797451491208582838353920 + (55230763571699394675369391709929360990476454395548488223480293329563576844826721889300145960783759386652257781690142189112860289853718807909993765571 : Int) * 510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485) * (184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 : Int) = (-53527978390555529618915930632498635135160583252805845512563774843512416660390865775034709392419463236888815876841151402777241329715986437549771904369414871561049 : Int) * 510541195973219449858047620669291535383792199450492185709461552515196204612160365988057942698160523987339035201270102396582776925032346485 * 2399949627476199706603720932549175305846826578116050473917222702655452279551910947040110693933695958701219827126825402603578047525007232797451491208582838353920 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082E0LogY) * q11EdgeS005G023082E0LogP6) / ((1 : Rat) - (q11EdgeS005G023082E0LogY ^ 2))))) = N3.frac (-53527978390555529618915930632498635135160583252805845512563774843512416660390865775034709392419463236888815876841151402777241329715986437549771904369414871561049) (184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (823004561485 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (36959224263133475481697302361257299710041129302987177298325229620893965105099428584417704686578917763998785337753111200095101931885111385080752964612175710650368 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-53527978390555529618915930632498635135160583252805845512563774843512416660390865775034709392419463236888815876841151402777241329715986437549771904369414871561049 : Int) * 823004561485 + (1 : Int) * 184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840) * (36959224263133475481697302361257299710041129302987177298325229620893965105099428584417704686578917763998785337753111200095101931885111385080752964612175710650368 : Int) = (-10705595678066198245268688499794392214909283329069446569544311615435781079517335436134211190262174127765518358474609141626733557617700573289412892297468959754821 : Int) * 184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 * 823004561485 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082E0LogY) * q11EdgeS005G023082E0LogP6) / ((1 : Rat) - (q11EdgeS005G023082E0LogY ^ 2))))) + ((q11EdgeS005G023082E0LogUp - q11EdgeS005G023082E0LogDown) / q11EdgeS005G023082E0LogDown)) = N3.frac (-10705595678066198245268688499794392214909283329069446569544311615435781079517335436134211190262174127765518358474609141626733557617700573289412892297468959754821) (36959224263133475481697302361257299710041129302987177298325229620893965105099428584417704686578917763998785337753111200095101931885111385080752964612175710650368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G023082E0LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36959224263133475481697302361257299710041129302987177298325229620893965105099428584417704686578917763998785337753111200095101931885111385080752964612175710650368 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (36959224263133475481697302361257299710041129302987177298325229620893965105099428584417704686578917763998785337753111200095101931885111385080752964612175710650368 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-10705595678066198245268688499794392214909283329069446569544311615435781079517335436134211190262174127765518358474609141626733557617700573289412892297468959754821 : Int) * 1 + (0 : Int) * 36959224263133475481697302361257299710041129302987177298325229620893965105099428584417704686578917763998785337753111200095101931885111385080752964612175710650368) * (36959224263133475481697302361257299710041129302987177298325229620893965105099428584417704686578917763998785337753111200095101931885111385080752964612175710650368 : Int) = (-10705595678066198245268688499794392214909283329069446569544311615435781079517335436134211190262174127765518358474609141626733557617700573289412892297468959754821 : Int) * 36959224263133475481697302361257299710041129302987177298325229620893965105099428584417704686578917763998785337753111200095101931885111385080752964612175710650368 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082E0LogY) * q11EdgeS005G023082E0LogP6) / ((1 : Rat) - (q11EdgeS005G023082E0LogY ^ 2))))) + ((q11EdgeS005G023082E0LogUp - q11EdgeS005G023082E0LogDown) / q11EdgeS005G023082E0LogDown)) + ((q11EdgeS005G023082E0LogK : Rat) * L2.hi)) = N3.frac (-10705595678066198245268688499794392214909283329069446569544311615435781079517335436134211190262174127765518358474609141626733557617700573289412892297468959754821) (36959224263133475481697302361257299710041129302987177298325229620893965105099428584417704686578917763998785337753111200095101931885111385080752964612175710650368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 : Nat) := by decide +kernel
  have hInt114 : (-318484144809 : Int) * 184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 ≤ (-53527978399061067208957637412505521458489704845339219489478242029928381833143656609138024563371685714849514822385599101157523226839366922187244600787553911458983 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-53527978399061067208957637412505521458489704845339219489478242029928381833143656609138024563371685714849514822385599101157523226839366922187244600787553911458983 : Int) * 1099511627776 < ((-318484144809 : Int)+1) * 184796121315667377408486511806286498550205646514935886491626148104469825525497142922088523432894588819993926688765556000475509659425556925403764823060878553251840 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082E0LogY) * q11EdgeS005G023082E0LogP6) / ((1 : Rat) - (q11EdgeS005G023082E0LogY ^ 2))))) + ((q11EdgeS005G023082E0LogK : Rat) * L2.lo))) = N3.frac (-318484144809) 1099511627776 := root129_rdn_cert (-318484144809 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (36959224263133475481697302361257299710041129302987177298325229620893965105099428584417704686578917763998785337753111200095101931885111385080752964612175710650368 : Nat) := by decide +kernel
  have hInt118 : ((-318484144756 : Int)-1) * 36959224263133475481697302361257299710041129302987177298325229620893965105099428584417704686578917763998785337753111200095101931885111385080752964612175710650368 < (-10705595678066198245268688499794392214909283329069446569544311615435781079517335436134211190262174127765518358474609141626733557617700573289412892297468959754821 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-10705595678066198245268688499794392214909283329069446569544311615435781079517335436134211190262174127765518358474609141626733557617700573289412892297468959754821 : Int) * 1099511627776 ≤ (-318484144756 : Int) * 36959224263133475481697302361257299710041129302987177298325229620893965105099428584417704686578917763998785337753111200095101931885111385080752964612175710650368 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082E0LogY) * q11EdgeS005G023082E0LogP6) / ((1 : Rat) - (q11EdgeS005G023082E0LogY ^ 2))))) + ((q11EdgeS005G023082E0LogUp - q11EdgeS005G023082E0LogDown) / q11EdgeS005G023082E0LogDown)) + ((q11EdgeS005G023082E0LogK : Rat) * L2.hi))) = N3.frac (-318484144756) 1099511627776 := root129_rup_cert (-318484144756 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G023082E0LogPositive.lo = N3.frac (-318484144809) (1099511627776) := by simp only [q11EdgeS005G023082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G023082E0LogPositive.hi = N3.frac (-79621036189) (274877906944) := by simp only [q11EdgeS005G023082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-318484144809 : Int) * 1099511627776 = (-318484144809 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082E0LogY) * q11EdgeS005G023082E0LogP6) / ((1 : Rat) - (q11EdgeS005G023082E0LogY ^ 2))))) + ((q11EdgeS005G023082E0LogK : Rat) * L2.lo))) = q11EdgeS005G023082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-318484144756 : Int) * 274877906944 = (-79621036189 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G023082E0LogY * q11EdgeS005G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082E0LogY) * q11EdgeS005G023082E0LogP6) / ((1 : Rat) - (q11EdgeS005G023082E0LogY ^ 2))))) + ((q11EdgeS005G023082E0LogUp - q11EdgeS005G023082E0LogDown) / q11EdgeS005G023082E0LogDown)) + ((q11EdgeS005G023082E0LogK : Rat) * L2.hi))) = q11EdgeS005G023082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G023082E0LogValue : QI := ⟨((-318484144809 : Rat) / 1099511627776), ((-79621036189 : Rat) / 274877906944)⟩
theorem q11EdgeS005G023082E0LogValue_exact : logI q11EdgeS005G023082E0LogArgument = q11EdgeS005G023082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082E0LogArgument q11EdgeS005G023082E0LogK q11EdgeS005G023082E0LogPositive q11EdgeS005G023082E0LogValue q11EdgeS005G023082E0LogK_exact q11EdgeS005G023082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082E0LogArgument = N3.frac (776591501137792540109882070481702788467651281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1037505046134888753246295861253029182025000000 < (776591501137792540109882070481702788467651281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082E0LogPositive.lo = N3.frac (-318484144809) (1099511627776) := by simp only [q11EdgeS005G023082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082E0LogPositive.hi = N3.frac (-79621036189) (274877906944) := by simp only [q11EdgeS005G023082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082E0LogValue.lo = N3.frac (-318484144809) (1099511627776) := by simp only [q11EdgeS005G023082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082E0LogValue.hi = N3.frac (-79621036189) (274877906944) := by simp only [q11EdgeS005G023082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-318484144809 : Int) * 1099511627776 = (-318484144809 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082E0LogPositive.lo = q11EdgeS005G023082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-79621036189 : Int) * 274877906944 = (-79621036189 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082E0LogPositive.hi = q11EdgeS005G023082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082E0AtanMagnitude : Rat := ((7945009162782040192841 : Rat) / 26710827964350000000000)
def q11EdgeS005G023082E0AtanReduced : Rat := ((7945009162782040192841 : Rat) / 26710827964350000000000)
def q11EdgeS005G023082E0AtanRatio : Rat := ((5069208686778160771364 : Rat) / 114788321020182040192841)
def q11EdgeS005G023082E0AtanDown : Rat := ((12138982967 : Rat) / 274877906944)
def q11EdgeS005G023082E0AtanUp : Rat := ((48555931869 : Rat) / 1099511627776)
def q11EdgeS005G023082E0AtanIndex : Nat := 1
theorem q11EdgeS005G023082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082E0AtanArgument = q11EdgeS005G023082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082E0AtanArgument = N3.frac (7945009162782040192841) (26710827964350000000000) := by simp only [q11EdgeS005G023082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 26710827964350000000000 ≤ (7945009162782040192841 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G023082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082E0AtanMagnitude = N3.frac (7945009162782040192841) (26710827964350000000000) := by simp only [q11EdgeS005G023082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7945009162782040192841 : Int) * 26710827964350000000000 = (7945009162782040192841 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082E0AtanArgument = q11EdgeS005G023082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082E0AtanMagnitude = q11EdgeS005G023082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G023082E0AtanMagnitude = N3.frac (7945009162782040192841) (26710827964350000000000) := by simp only [q11EdgeS005G023082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (7945009162782040192841 : Int) * 1 ≤ (1 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082E0AtanReduced = N3.frac (7945009162782040192841) (26710827964350000000000) := by simp only [q11EdgeS005G023082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7945009162782040192841 : Int) * 26710827964350000000000 = (7945009162782040192841 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082E0AtanMagnitude = q11EdgeS005G023082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082E0AtanIndex_exact : atIdx q11EdgeS005G023082E0AtanReduced = q11EdgeS005G023082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G023082E0AtanReduced = N3.frac (7945009162782040192841) (26710827964350000000000) := by simp only [q11EdgeS005G023082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 26710827964350000000000 ≤ (7945009162782040192841 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (7945009162782040192841 : Int) * 8 < (3 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G023082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G023082E0AtanIndex]
theorem q11EdgeS005G023082E0AtanRatio_exact : (q11EdgeS005G023082E0AtanReduced - (q11EdgeS005G023082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082E0AtanReduced * ((q11EdgeS005G023082E0AtanIndex : Rat) / 4)) = q11EdgeS005G023082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G023082E0AtanReduced = N3.frac (7945009162782040192841) (26710827964350000000000) := by simp only [q11EdgeS005G023082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G023082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G023082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G023082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7945009162782040192841 : Int) * 4 - (1 : Int) * 26710827964350000000000) * (26710827964350000000000 : Int) = (1267302171694540192841 : Int) * 26710827964350000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082E0AtanReduced - ((q11EdgeS005G023082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1267302171694540192841) (26710827964350000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106843311857400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7945009162782040192841 : Int) * (1 : Int) * (106843311857400000000000 : Int) = (7945009162782040192841 : Int) * 26710827964350000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082E0AtanReduced * ((q11EdgeS005G023082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (7945009162782040192841) (106843311857400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (106843311857400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (106843311857400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 106843311857400000000000 + (7945009162782040192841 : Int) * 1) * (106843311857400000000000 : Int) = (114788321020182040192841 : Int) * 1 * 106843311857400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082E0AtanReduced * ((q11EdgeS005G023082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (114788321020182040192841) (106843311857400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (106843311857400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (114788321020182040192841 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (114788321020182040192841 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1267302171694540192841 : Int) * 106843311857400000000000 * (114788321020182040192841 : Int) = (5069208686778160771364 : Int) * 26710827964350000000000 * (114788321020182040192841 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082E0AtanReduced - ((q11EdgeS005G023082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082E0AtanReduced * ((q11EdgeS005G023082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5069208686778160771364) (114788321020182040192841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082E0AtanRatio = N3.frac (5069208686778160771364) (114788321020182040192841) := by simp only [q11EdgeS005G023082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (114788321020182040192841 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (114788321020182040192841 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5069208686778160771364 : Int) * 114788321020182040192841 = (5069208686778160771364 : Int) * 114788321020182040192841 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082E0AtanReduced - ((q11EdgeS005G023082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082E0AtanReduced * ((q11EdgeS005G023082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082E0AtanDown_exact : rdn q11EdgeS005G023082E0AtanRatio = q11EdgeS005G023082E0AtanDown := by
  have hBridge1 : q11EdgeS005G023082E0AtanRatio = N3.frac (5069208686778160771364) (114788321020182040192841) := by simp only [q11EdgeS005G023082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (114788321020182040192841 : Nat) := by decide +kernel
  have hInt3 : (48555931868 : Int) * 114788321020182040192841 ≤ (5069208686778160771364 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5069208686778160771364 : Int) * 1099511627776 < ((48555931868 : Int)+1) * 114788321020182040192841 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082E0AtanRatio) = N3.frac (48555931868) 1099511627776 := root129_rdn_cert (48555931868 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (48555931868 : Int) * 274877906944 = (12138982967 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082E0AtanRatio) = q11EdgeS005G023082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082E0AtanUp_exact : rup q11EdgeS005G023082E0AtanRatio = q11EdgeS005G023082E0AtanUp := by
  have hBridge1 : q11EdgeS005G023082E0AtanRatio = N3.frac (5069208686778160771364) (114788321020182040192841) := by simp only [q11EdgeS005G023082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (114788321020182040192841 : Nat) := by decide +kernel
  have hInt3 : ((48555931869 : Int)-1) * 114788321020182040192841 < (5069208686778160771364 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5069208686778160771364 : Int) * 1099511627776 ≤ (48555931869 : Int) * 114788321020182040192841 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082E0AtanRatio) = N3.frac (48555931869) 1099511627776 := root129_rup_cert (48555931869 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082E0AtanUp = N3.frac (48555931869) (1099511627776) := by simp only [q11EdgeS005G023082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (48555931869 : Int) * 1099511627776 = (48555931869 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082E0AtanRatio) = q11EdgeS005G023082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082E0AtanH0 : Rat := ((8527456357987156035837361950828903822289826160050221056505842389212312225579984669470716073323822763781204948293670933 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G023082E0AtanH1 : Rat := ((37600437030128868241021845510689291079947945039505442575364234103723803501531177058096130688763 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G023082E0AtanH2 : Rat := ((298516101613106461016570715558459723043779178240938097590916744065464053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G023082E0AtanH3 : Rat := ((564334149964690488260488367958806074313118089119 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G023082E0AtanH4 : Rat := ((829810306817799512502695 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G023082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082E0AtanP1 : Rat := ((147354907473116123089 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G023082E0AtanP2 : Rat := ((21713468756410613859799161372765798901921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G023082E0AtanP3 : Rat := ((3199586179521283815970736207480686050829709001997676874553969 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G023082E0AtanP4 : Rat := ((471474725435619889967227913546963652876590347040944404833135007549407409377490241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G023082E0AtanP5 : Rat := ((69474114542478597606022321255268506923812159241886075523609639515726575451431382500011872726852274449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G023082E0AtanP6 : Rat := ((10237351720183605027104430892613171368476312722068875440375516167086662897783567207718532708674211025169713996732693652961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G023082E0AtanH6_exact : hsum (-q11EdgeS005G023082E0AtanDown ^ 2) 6 0 = q11EdgeS005G023082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge8 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (-147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082E0AtanH5_exact : hsum (-q11EdgeS005G023082E0AtanDown ^ 2) 5 1 = q11EdgeS005G023082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge8 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (-147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-147354907473116123089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH6)) = q11EdgeS005G023082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082E0AtanDown ^ 2) 5 0 q11EdgeS005G023082E0AtanH6 q11EdgeS005G023082E0AtanH5 q11EdgeS005G023082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d3e316cad34afbff : q11EdgeS005G023082E0AtanH4 = N3.frac (829810306817799512502695) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanH4_exact : hsum (-q11EdgeS005G023082E0AtanDown ^ 2) 4 2 = q11EdgeS005G023082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge8 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (-147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E0AtanH4 = N3.frac (829810306817799512502695) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d3e316cad34afbff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-147354907473116123089 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-147354907473116123089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH5) = N3.frac (-147354907473116123089) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-147354907473116123089 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829810306817799512502695 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH5)) = N3.frac (829810306817799512502695) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829810306817799512502695 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829810306817799512502695 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH5)) = q11EdgeS005G023082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082E0AtanDown ^ 2) 4 1 q11EdgeS005G023082E0AtanH5 q11EdgeS005G023082E0AtanH4 q11EdgeS005G023082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0612b59e131a0175 : q11EdgeS005G023082E0AtanH3 = N3.frac (564334149964690488260488367958806074313118089119) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanH3_exact : hsum (-q11EdgeS005G023082E0AtanDown ^ 2) 3 3 = q11EdgeS005G023082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge8 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (-147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E0AtanH3 = N3.frac (564334149964690488260488367958806074313118089119) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0612b59e131a0175
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082E0AtanH4 = N3.frac (829810306817799512502695) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d3e316cad34afbff
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-147354907473116123089 : Int) * (829810306817799512502695 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-122276620981374948370410849027714242064224855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH4) = N3.frac (-122276620981374948370410849027714242064224855) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-122276620981374948370410849027714242064224855 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564334149964690488260488367958806074313118089119 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH4)) = N3.frac (564334149964690488260488367958806074313118089119) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564334149964690488260488367958806074313118089119 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564334149964690488260488367958806074313118089119 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH4)) = q11EdgeS005G023082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082E0AtanDown ^ 2) 3 2 q11EdgeS005G023082E0AtanH4 q11EdgeS005G023082E0AtanH3 q11EdgeS005G023082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_19f4825f959a1f78 : q11EdgeS005G023082E0AtanH2 = N3.frac (298516101613106461016570715558459723043779178240938097590916744065464053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanH2_exact : hsum (-q11EdgeS005G023082E0AtanDown ^ 2) 2 4 = q11EdgeS005G023082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge8 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (-147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E0AtanH2 = N3.frac (298516101613106461016570715558459723043779178240938097590916744065464053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_19f4825f959a1f78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082E0AtanH3 = N3.frac (564334149964690488260488367958806074313118089119) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0612b59e131a0175
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-147354907473116123089 : Int) * (564334149964690488260488367958806074313118089119 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-83157406451966605339429545282788373101895823238354015912017275568591 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH3) = N3.frac (-83157406451966605339429545282788373101895823238354015912017275568591) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-83157406451966605339429545282788373101895823238354015912017275568591 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298516101613106461016570715558459723043779178240938097590916744065464053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH3)) = N3.frac (298516101613106461016570715558459723043779178240938097590916744065464053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298516101613106461016570715558459723043779178240938097590916744065464053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298516101613106461016570715558459723043779178240938097590916744065464053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH3)) = q11EdgeS005G023082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082E0AtanDown ^ 2) 2 3 q11EdgeS005G023082E0AtanH3 q11EdgeS005G023082E0AtanH2 q11EdgeS005G023082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c2ee9bbc83b17762 : q11EdgeS005G023082E0AtanH1 = N3.frac (37600437030128868241021845510689291079947945039505442575364234103723803501531177058096130688763) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanH1_exact : hsum (-q11EdgeS005G023082E0AtanDown ^ 2) 1 5 = q11EdgeS005G023082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge8 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (-147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E0AtanH1 = N3.frac (37600437030128868241021845510689291079947945039505442575364234103723803501531177058096130688763) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c2ee9bbc83b17762
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082E0AtanH2 = N3.frac (298516101613106461016570715558459723043779178240938097590916744065464053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_19f4825f959a1f78
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-147354907473116123089 : Int) * (298516101613106461016570715558459723043779178240938097590916744065464053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-43987812532434633219030811116017336283190875441059336391641400345162918095285272173052819717 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH2) = N3.frac (-43987812532434633219030811116017336283190875441059336391641400345162918095285272173052819717) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-43987812532434633219030811116017336283190875441059336391641400345162918095285272173052819717 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37600437030128868241021845510689291079947945039505442575364234103723803501531177058096130688763 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH2)) = N3.frac (37600437030128868241021845510689291079947945039505442575364234103723803501531177058096130688763) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37600437030128868241021845510689291079947945039505442575364234103723803501531177058096130688763 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37600437030128868241021845510689291079947945039505442575364234103723803501531177058096130688763 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH2)) = q11EdgeS005G023082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082E0AtanDown ^ 2) 1 4 q11EdgeS005G023082E0AtanH2 q11EdgeS005G023082E0AtanH1 q11EdgeS005G023082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1813397a5145507f : q11EdgeS005G023082E0AtanH0 = N3.frac (8527456357987156035837361950828903822289826160050221056505842389212312225579984669470716073323822763781204948293670933) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanH0_exact : hsum (-q11EdgeS005G023082E0AtanDown ^ 2) 0 6 = q11EdgeS005G023082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge8 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (-147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E0AtanH0 = N3.frac (8527456357987156035837361950828903822289826160050221056505842389212312225579984669470716073323822763781204948293670933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1813397a5145507f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082E0AtanH1 = N3.frac (37600437030128868241021845510689291079947945039505442575364234103723803501531177058096130688763) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c2ee9bbc83b17762
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-147354907473116123089 : Int) * (37600437030128868241021845510689291079947945039505442575364234103723803501531177058096130688763 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5540608919523368571817670858447542372754875709952237521709901144651895559880003563685962499691779680980425857148907 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH1) = N3.frac (-5540608919523368571817670858447542372754875709952237521709901144651895559880003563685962499691779680980425857148907) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5540608919523368571817670858447542372754875709952237521709901144651895559880003563685962499691779680980425857148907 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527456357987156035837361950828903822289826160050221056505842389212312225579984669470716073323822763781204948293670933 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH1)) = N3.frac (8527456357987156035837361950828903822289826160050221056505842389212312225579984669470716073323822763781204948293670933) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527456357987156035837361950828903822289826160050221056505842389212312225579984669470716073323822763781204948293670933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527456357987156035837361950828903822289826160050221056505842389212312225579984669470716073323822763781204948293670933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082E0AtanDown ^ 2)) * q11EdgeS005G023082E0AtanH1)) = q11EdgeS005G023082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082E0AtanDown ^ 2) 0 5 q11EdgeS005G023082E0AtanH1 q11EdgeS005G023082E0AtanH0 q11EdgeS005G023082E0AtanH1_exact hBridge33
theorem q11EdgeS005G023082E0AtanP0_exact : (q11EdgeS005G023082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G023082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b66ff2e5054d249d : q11EdgeS005G023082E0AtanP1 = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanP1_exact : (q11EdgeS005G023082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G023082E0AtanP1 = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b66ff2e5054d249d
  have hBridge2 : q11EdgeS005G023082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge10 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (147354907473116123089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082E0AtanP0 * (q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147354907473116123089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (147354907473116123089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082E0AtanP0 * (q11EdgeS005G023082E0AtanDown ^ 2)) = q11EdgeS005G023082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E0AtanDown ^ 2) 0 q11EdgeS005G023082E0AtanP0 q11EdgeS005G023082E0AtanP1 q11EdgeS005G023082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bc25940ca4897253 : q11EdgeS005G023082E0AtanP2 = N3.frac (21713468756410613859799161372765798901921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanP2_exact : (q11EdgeS005G023082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G023082E0AtanP2 = N3.frac (21713468756410613859799161372765798901921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bc25940ca4897253
  have hBridge2 : q11EdgeS005G023082E0AtanP1 = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b66ff2e5054d249d
  have hBridge3 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge10 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147354907473116123089 : Int) * (147354907473116123089 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (21713468756410613859799161372765798901921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082E0AtanP1 * (q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (21713468756410613859799161372765798901921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21713468756410613859799161372765798901921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (21713468756410613859799161372765798901921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082E0AtanP1 * (q11EdgeS005G023082E0AtanDown ^ 2)) = q11EdgeS005G023082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E0AtanDown ^ 2) 1 q11EdgeS005G023082E0AtanP1 q11EdgeS005G023082E0AtanP2 q11EdgeS005G023082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e79ada44c476e400 : q11EdgeS005G023082E0AtanP3 = N3.frac (3199586179521283815970736207480686050829709001997676874553969) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanP3_exact : (q11EdgeS005G023082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G023082E0AtanP3 = N3.frac (3199586179521283815970736207480686050829709001997676874553969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e79ada44c476e400
  have hBridge2 : q11EdgeS005G023082E0AtanP2 = N3.frac (21713468756410613859799161372765798901921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bc25940ca4897253
  have hBridge3 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge10 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21713468756410613859799161372765798901921 : Int) * (147354907473116123089 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3199586179521283815970736207480686050829709001997676874553969 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082E0AtanP2 * (q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (3199586179521283815970736207480686050829709001997676874553969) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3199586179521283815970736207480686050829709001997676874553969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3199586179521283815970736207480686050829709001997676874553969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082E0AtanP2 * (q11EdgeS005G023082E0AtanDown ^ 2)) = q11EdgeS005G023082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E0AtanDown ^ 2) 2 q11EdgeS005G023082E0AtanP2 q11EdgeS005G023082E0AtanP3 q11EdgeS005G023082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7bada1c75c7feb8e : q11EdgeS005G023082E0AtanP4 = N3.frac (471474725435619889967227913546963652876590347040944404833135007549407409377490241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanP4_exact : (q11EdgeS005G023082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G023082E0AtanP4 = N3.frac (471474725435619889967227913546963652876590347040944404833135007549407409377490241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7bada1c75c7feb8e
  have hBridge2 : q11EdgeS005G023082E0AtanP3 = N3.frac (3199586179521283815970736207480686050829709001997676874553969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e79ada44c476e400
  have hBridge3 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge10 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3199586179521283815970736207480686050829709001997676874553969 : Int) * (147354907473116123089 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (471474725435619889967227913546963652876590347040944404833135007549407409377490241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082E0AtanP3 * (q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (471474725435619889967227913546963652876590347040944404833135007549407409377490241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (471474725435619889967227913546963652876590347040944404833135007549407409377490241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (471474725435619889967227913546963652876590347040944404833135007549407409377490241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082E0AtanP3 * (q11EdgeS005G023082E0AtanDown ^ 2)) = q11EdgeS005G023082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E0AtanDown ^ 2) 3 q11EdgeS005G023082E0AtanP3 q11EdgeS005G023082E0AtanP4 q11EdgeS005G023082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ed36c94574787c7 : q11EdgeS005G023082E0AtanP5 = N3.frac (69474114542478597606022321255268506923812159241886075523609639515726575451431382500011872726852274449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanP5_exact : (q11EdgeS005G023082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G023082E0AtanP5 = N3.frac (69474114542478597606022321255268506923812159241886075523609639515726575451431382500011872726852274449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5ed36c94574787c7
  have hBridge2 : q11EdgeS005G023082E0AtanP4 = N3.frac (471474725435619889967227913546963652876590347040944404833135007549407409377490241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7bada1c75c7feb8e
  have hBridge3 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge10 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (471474725435619889967227913546963652876590347040944404833135007549407409377490241 : Int) * (147354907473116123089 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (69474114542478597606022321255268506923812159241886075523609639515726575451431382500011872726852274449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082E0AtanP4 * (q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (69474114542478597606022321255268506923812159241886075523609639515726575451431382500011872726852274449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69474114542478597606022321255268506923812159241886075523609639515726575451431382500011872726852274449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (69474114542478597606022321255268506923812159241886075523609639515726575451431382500011872726852274449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082E0AtanP4 * (q11EdgeS005G023082E0AtanDown ^ 2)) = q11EdgeS005G023082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E0AtanDown ^ 2) 4 q11EdgeS005G023082E0AtanP4 q11EdgeS005G023082E0AtanP5 q11EdgeS005G023082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4205ecc0f480fa3d : q11EdgeS005G023082E0AtanP6 = N3.frac (10237351720183605027104430892613171368476312722068875440375516167086662897783567207718532708674211025169713996732693652961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanP6_exact : (q11EdgeS005G023082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G023082E0AtanP6 = N3.frac (10237351720183605027104430892613171368476312722068875440375516167086662897783567207718532708674211025169713996732693652961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4205ecc0f480fa3d
  have hBridge2 : q11EdgeS005G023082E0AtanP5 = N3.frac (69474114542478597606022321255268506923812159241886075523609639515726575451431382500011872726852274449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5ed36c94574787c7
  have hBridge3 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12138982967 : Int) * (12138982967 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (147354907473116123089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E0AtanDown ^ 2) = (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanDown) := pow_two q11EdgeS005G023082E0AtanDown
  have hBridge10 : (q11EdgeS005G023082E0AtanDown ^ 2) = N3.frac (147354907473116123089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69474114542478597606022321255268506923812159241886075523609639515726575451431382500011872726852274449 : Int) * (147354907473116123089 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (10237351720183605027104430892613171368476312722068875440375516167086662897783567207718532708674211025169713996732693652961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082E0AtanP5 * (q11EdgeS005G023082E0AtanDown ^ 2)) = N3.frac (10237351720183605027104430892613171368476312722068875440375516167086662897783567207718532708674211025169713996732693652961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10237351720183605027104430892613171368476312722068875440375516167086662897783567207718532708674211025169713996732693652961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (10237351720183605027104430892613171368476312722068875440375516167086662897783567207718532708674211025169713996732693652961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082E0AtanP5 * (q11EdgeS005G023082E0AtanDown ^ 2)) = q11EdgeS005G023082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E0AtanDown ^ 2) 5 q11EdgeS005G023082E0AtanP5 q11EdgeS005G023082E0AtanP6 q11EdgeS005G023082E0AtanP5_exact hBridge19
def q11EdgeS005G023082E0AtanSeries : QI := ⟨((101677493164505056726819470347504833640097996728215189271578653269107967454782298963298353888851297659146512507813505059773138801915944466950377541684593 : Rat) / (45045 * 2 ^ 494)), ((101677493166600446409515083978515403808548648594335675874654172030517493843127873168374726112474407117303692217839658169883863220812629703179013800112783 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G023082E0AtanShifted : QI := ⟨((63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G023082E0AtanPositive : QI := ⟨((63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G023082E0AtanValue : QI := ⟨((317881292403 : Rat) / 1099511627776), ((317881292405 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5fdcdaef6bedbd22 : q11EdgeS005G023082E0AtanSeries.lo = N3.frac (101677493164505056726819470347504833640097996728215189271578653269107967454782298963298353888851297659146512507813505059773138801915944466950377541684593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8fdf373961e39e7c : q11EdgeS005G023082E0AtanSeries.hi = N3.frac (101677493166600446409515083978515403808548648594335675874654172030517493843127873168374726112474407117303692217839658169883863220812629703179013800112783) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanSeries_exact : atser q11EdgeS005G023082E0AtanRatio = q11EdgeS005G023082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082E0AtanRatio q11EdgeS005G023082E0AtanDown q11EdgeS005G023082E0AtanUp q11EdgeS005G023082E0AtanH0 q11EdgeS005G023082E0AtanP6 q11EdgeS005G023082E0AtanSeries
    q11EdgeS005G023082E0AtanDown_exact q11EdgeS005G023082E0AtanUp_exact q11EdgeS005G023082E0AtanH0_exact q11EdgeS005G023082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082E0AtanDown = N3.frac (12138982967) (274877906944) := by simp only [q11EdgeS005G023082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082E0AtanUp = N3.frac (48555931869) (1099511627776) := by simp only [q11EdgeS005G023082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082E0AtanH0 = N3.frac (8527456357987156035837361950828903822289826160050221056505842389212312225579984669470716073323822763781204948293670933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1813397a5145507f
  have hBridge7 : q11EdgeS005G023082E0AtanP6 = N3.frac (10237351720183605027104430892613171368476312722068875440375516167086662897783567207718532708674211025169713996732693652961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4205ecc0f480fa3d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (12138982967 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G023082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12138982967 : Int) * (8527456357987156035837361950828903822289826160050221056505842389212312225579984669470716073323822763781204948293670933 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (103514647481441941523800978303325955030057394694240649269509165298634842653001295598826147319371007604866911382072987169589998211 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanH0) = N3.frac (103514647481441941523800978303325955030057394694240649269509165298634842653001295598826147319371007604866911382072987169589998211) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12138982967 : Int) * (10237351720183605027104430892613171368476312722068875440375516167086662897783567207718532708674211025169713996732693652961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (124271038158496931536676259935659893361786040876159483971563014836098126929065584386995019480828620786698766490599661905322588115287 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanP6) = N3.frac (124271038158496931536676259935659893361786040876159483971563014836098126929065584386995019480828620786698766490599661905322588115287) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (124271038158496931536676259935659893361786040876159483971563014836098126929065584386995019480828620786698766490599661905322588115287 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (124271038158496931536676259935659893361786040876159483971563014836098126929065584386995019480828620786698766490599661905322588115287 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanP6) / (13 : Rat)) = N3.frac (124271038158496931536676259935659893361786040876159483971563014836098126929065584386995019480828620786698766490599661905322588115287) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((103514647481441941523800978303325955030057394694240649269509165298634842653001295598826147319371007604866911382072987169589998211 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (124271038158496931536676259935659893361786040876159483971563014836098126929065584386995019480828620786698766490599661905322588115287 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (101677493164505056726819470347504833640097996728215189271578653269107967454782298963298353888851297659146512507813505059773138801915944466950377541684593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanH0) - ((q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanP6) / (13 : Rat))) = N3.frac (101677493164505056726819470347504833640097996728215189271578653269107967454782298963298353888851297659146512507813505059773138801915944466950377541684593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((103514647481441941523800978303325955030057394694240649269509165298634842653001295598826147319371007604866911382072987169589998211 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (124271038158496931536676259935659893361786040876159483971563014836098126929065584386995019480828620786698766490599661905322588115287 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (101677493164505057588017764785888569189264478082338250268755916540893191377713991777458373507275797461021997509955847111595590581771601470835913180623503 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanH0) + ((q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanP6) / (13 : Rat))) = N3.frac (101677493164505057588017764785888569189264478082338250268755916540893191377713991777458373507275797461021997509955847111595590581771601470835913180623503) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((48555931869 : Int) * 274877906944 - (12138982967 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G023082E0AtanUp - q11EdgeS005G023082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((101677493164505057588017764785888569189264478082338250268755916540893191377713991777458373507275797461021997509955847111595590581771601470835913180623503 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (101677493166600446409515083978515403808548648594335675874654172030517493843127873168374726112474407117303692217839658169883863220812629703179013800112783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanH0) + ((q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G023082E0AtanUp - q11EdgeS005G023082E0AtanDown)) = N3.frac (101677493166600446409515083978515403808548648594335675874654172030517493843127873168374726112474407117303692217839658169883863220812629703179013800112783) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G023082E0AtanSeries.lo = N3.frac (101677493164505056726819470347504833640097996728215189271578653269107967454782298963298353888851297659146512507813505059773138801915944466950377541684593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fdcdaef6bedbd22
  have hBridge52 : q11EdgeS005G023082E0AtanSeries.hi = N3.frac (101677493166600446409515083978515403808548648594335675874654172030517493843127873168374726112474407117303692217839658169883863220812629703179013800112783) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8fdf373961e39e7c
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (101677493164505056726819470347504833640097996728215189271578653269107967454782298963298353888851297659146512507813505059773138801915944466950377541684593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (101677493164505056726819470347504833640097996728215189271578653269107967454782298963298353888851297659146512507813505059773138801915944466950377541684593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanH0) - ((q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanP6) / (13 : Rat))) = q11EdgeS005G023082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (101677493166600446409515083978515403808548648594335675874654172030517493843127873168374726112474407117303692217839658169883863220812629703179013800112783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (101677493166600446409515083978515403808548648594335675874654172030517493843127873168374726112474407117303692217839658169883863220812629703179013800112783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanH0) + ((q11EdgeS005G023082E0AtanDown * q11EdgeS005G023082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G023082E0AtanUp - q11EdgeS005G023082E0AtanDown)) = q11EdgeS005G023082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_98393827a7eea1b5 : q11EdgeS005G023082E0AtanShifted.lo = N3.frac (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7807bb8a2948abe4 : q11EdgeS005G023082E0AtanShifted.hi = N3.frac (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanShifted_exact : atanS q11EdgeS005G023082E0AtanReduced = q11EdgeS005G023082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082E0AtanReduced q11EdgeS005G023082E0AtanRatio q11EdgeS005G023082E0AtanIndex q11EdgeS005G023082E0AtanSeries q11EdgeS005G023082E0AtanShifted
    q11EdgeS005G023082E0AtanIndex_exact q11EdgeS005G023082E0AtanRatio_exact q11EdgeS005G023082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082E0AtanSeries.lo = N3.frac (101677493164505056726819470347504833640097996728215189271578653269107967454782298963298353888851297659146512507813505059773138801915944466950377541684593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fdcdaef6bedbd22
  have hBridge9 : q11EdgeS005G023082E0AtanSeries.hi = N3.frac (101677493166600446409515083978515403808548648594335675874654172030517493843127873168374726112474407117303692217839658169883863220812629703179013800112783) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8fdf373961e39e7c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (101677493164505056726819470347504833640097996728215189271578653269107967454782298963298353888851297659146512507813505059773138801915944466950377541684593 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G023082E0AtanSeries.lo) = N3.frac (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (101677493166600446409515083978515403808548648594335675874654172030517493843127873168374726112474407117303692217839658169883863220812629703179013800112783 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G023082E0AtanSeries.hi) = N3.frac (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082E0AtanShifted.lo = N3.frac (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_98393827a7eea1b5
  have hBridge21 : q11EdgeS005G023082E0AtanShifted.hi = N3.frac (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7807bb8a2948abe4
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G023082E0AtanSeries.lo) = q11EdgeS005G023082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G023082E0AtanSeries.hi) = q11EdgeS005G023082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_29d363ce5ae98e9e : q11EdgeS005G023082E0AtanPositive.lo = N3.frac (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_714ac5220fe20250 : q11EdgeS005G023082E0AtanPositive.hi = N3.frac (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G023082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E0AtanPositive_exact : atanP q11EdgeS005G023082E0AtanMagnitude = q11EdgeS005G023082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082E0AtanMagnitude q11EdgeS005G023082E0AtanReduced q11EdgeS005G023082E0AtanShifted q11EdgeS005G023082E0AtanPositive
    q11EdgeS005G023082E0AtanReduced_exact q11EdgeS005G023082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082E0AtanMagnitude = N3.frac (7945009162782040192841) (26710827964350000000000) := by simp only [q11EdgeS005G023082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (7945009162782040192841 : Int) * 1 ≤ (1 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082E0AtanShifted.lo = N3.frac (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_98393827a7eea1b5
  have hBridge10 : q11EdgeS005G023082E0AtanShifted.hi = N3.frac (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7807bb8a2948abe4
  have hBridge11 : q11EdgeS005G023082E0AtanPositive.lo = N3.frac (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_29d363ce5ae98e9e
  have hBridge12 : q11EdgeS005G023082E0AtanPositive.hi = N3.frac (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_714ac5220fe20250
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G023082E0AtanShifted.lo = q11EdgeS005G023082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G023082E0AtanShifted.hi = q11EdgeS005G023082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G023082E0AtanValue_exact : atanI q11EdgeS005G023082E0AtanArgument = q11EdgeS005G023082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082E0AtanArgument q11EdgeS005G023082E0AtanMagnitude q11EdgeS005G023082E0AtanPositive q11EdgeS005G023082E0AtanValue
    q11EdgeS005G023082E0AtanMagnitude_exact q11EdgeS005G023082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082E0AtanArgument = N3.frac (7945009162782040192841) (26710827964350000000000) := by simp only [q11EdgeS005G023082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 26710827964350000000000 ≤ (7945009162782040192841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G023082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082E0AtanPositive.lo = N3.frac (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_29d363ce5ae98e9e
  have hBridge10 : q11EdgeS005G023082E0AtanPositive.hi = N3.frac (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_714ac5220fe20250
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (317881292403 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 219286947370563947117570813594315167765198098576304677981091161271830897276242610113634682555135772251068411013380504338711825013031721446419817578549596412719415689216 rfl
  have hInt13 : (63522806803365533623536973591680870082959196112926359709410812499468063005155105939896844520590516010129405562067623613641687360020333143501512544004674040809322465441 : Int) * 1099511627776 < ((317881292403 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 430495518473349855216760180736670113623156636732236847738096925551712059907924821239049339387658750329095412187872736796696962708186071739308949450403587280584310783 rfl
  have hBridge14 : (rdn q11EdgeS005G023082E0AtanPositive.lo) = N3.frac (317881292403) 1099511627776 := root129_rdn_cert (317881292403 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((317881292405 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 219287038156913992583248631394843967838638250443765705939504945052679429892265771842273851836306970620451788866796412131712576192225538181031773389139279388302662172671 rfl
  have hInt17 : (63522806803565365556301353319893882170081293693387428980707120663257319511923968050983493992156561497013959745639132892303906622415297453902971736014872537181089937247 : Int) * 1099511627776 ≤ (317881292405 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 430404732123304389538942380207870040183004769271208889324313144703179443884763092599880058216460380945717558771964943795945783514369337127353138860720611697337827328 rfl
  have hBridge18 : (rup q11EdgeS005G023082E0AtanPositive.hi) = N3.frac (317881292405) 1099511627776 := root129_rup_cert (317881292405 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G023082E0AtanValue.lo = N3.frac (317881292403) (1099511627776) := by simp only [q11EdgeS005G023082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G023082E0AtanValue.hi = N3.frac (317881292405) (1099511627776) := by simp only [q11EdgeS005G023082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (317881292403 : Int) * 1099511627776 = (317881292403 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G023082E0AtanPositive.lo) = q11EdgeS005G023082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (317881292405 : Int) * 1099511627776 = (317881292405 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G023082E0AtanPositive.hi) = q11EdgeS005G023082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G023082E0 : EV := ⟨⟨((-11719356761 : Rat) / 274877906944), ((-23438713517 : Rat) / 549755813888)⟩, ⟨((-318484144809 : Rat) / 2199023255552), ((-79621036189 : Rat) / 549755813888)⟩, ⟨((317881292403 : Rat) / 1099511627776), ((317881292405 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G023082E0AtU_exact : edge q11EdgeS005G023082E0U q11EdgeS005G023082Y = q11EdgeS005G023082E0 := by
  refine q11Edge082_exact q11EdgeS005G023082E0U q11EdgeS005G023082Y q11EdgeS005G023082E0LogArgument q11EdgeS005G023082E0AtanArgument q11EdgeS005G023082E0LogValue q11EdgeS005G023082E0AtanValue q11EdgeS005G023082E0
    q11EdgeS005G023082E0LogArgument_exact q11EdgeS005G023082E0AtanArgument_exact q11EdgeS005G023082E0LogValue_exact q11EdgeS005G023082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082E0U = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (32210325147922502045000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 32210325147922502045000 ≤ (7945009162782040192841 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G023082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082E0LogValue.lo = N3.frac (-318484144809) (1099511627776) := by simp only [q11EdgeS005G023082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082E0LogValue.hi = N3.frac (-79621036189) (274877906944) := by simp only [q11EdgeS005G023082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-318484144809 : Int) * (2199023255552 : Int) = (-318484144809 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.lo) = N3.frac (-318484144809) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-79621036189 : Int) * (549755813888 : Int) = (-79621036189 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.hi) = N3.frac (-79621036189) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082E0AtanValue.lo = N3.frac (317881292403) (1099511627776) := by simp only [q11EdgeS005G023082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082E0AtanValue.hi = N3.frac (317881292405) (1099511627776) := by simp only [q11EdgeS005G023082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-318484144809 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2517507400361 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.lo) - (1 : Rat)) = N3.frac (-2517507400361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7945009162782040192841 : Int) * (-2517507400361 : Int) * (70831254069172996416393277603840000 : Int) = (-20001619363239739080338961033015601 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.lo) - (1 : Rat))) = N3.frac (-20001619363239739080338961033015601) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (317881292403 : Int) * (55336917241541403450307248128 : Int) = (13266988303846518140364140625 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082E0AtanValue.lo) = N3.frac (13266988303846518140364140625) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-20001619363239739080338961033015601 : Int) * 55336917241541403450307248128 + (13266988303846518140364140625 : Int) * 70831254069172996416393277603840000) * (70831254069172996416393277603840000 : Int) = (-3019874334316195860672861033015601 : Int) * 70831254069172996416393277603840000 * 55336917241541403450307248128 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082E0AtanValue.lo)) = N3.frac (-3019874334316195860672861033015601) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-79621036189 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-629376850077 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.hi) - (1 : Rat)) = N3.frac (-629376850077) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (7945009162782040192841 : Int) * (-629376850077 : Int) * (17707813517293249104098319400960000 : Int) = (-5000404840704663398677878225698757 : Int) * 32210325147922502045000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.hi) - (1 : Rat))) = N3.frac (-5000404840704663398677878225698757) (17707813517293249104098319400960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (317881292405 : Int) * (55336917241541403450307248128 : Int) = (13266988303929989477752734375 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082E0AtanValue.hi) = N3.frac (13266988303929989477752734375) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-5000404840704663398677878225698757 : Int) * 55336917241541403450307248128 + (13266988303929989477752734375 : Int) * 17707813517293249104098319400960000) * (17707813517293249104098319400960000 : Int) = (-754968583447066765797003225698757 : Int) * 17707813517293249104098319400960000 * 55336917241541403450307248128 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082E0AtanValue.hi)) = N3.frac (-754968583447066765797003225698757) (17707813517293249104098319400960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (70831254069172996416393277603840000 : Nat) := by decide +kernel
  have hInt79 : (-46877427044 : Int) * 70831254069172996416393277603840000 ≤ (-3019874334316195860672861033015601 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-3019874334316195860672861033015601 : Int) * 1099511627776 < ((-46877427044 : Int)+1) * 70831254069172996416393277603840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082E0AtanValue.lo))) = N3.frac (-46877427044) 1099511627776 := root129_rdn_cert (-46877427044 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17707813517293249104098319400960000 : Nat) := by decide +kernel
  have hInt83 : ((-46877427034 : Int)-1) * 17707813517293249104098319400960000 < (-754968583447066765797003225698757 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-754968583447066765797003225698757 : Int) * 1099511627776 ≤ (-46877427034 : Int) * 17707813517293249104098319400960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082E0AtanValue.hi))) = N3.frac (-46877427034) 1099511627776 := root129_rup_cert (-46877427034 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082E0.g.lo = N3.frac (-11719356761) (274877906944) := by simp only [q11EdgeS005G023082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-46877427044 : Int) * 274877906944 = (-11719356761 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082E0AtanValue.lo))) = q11EdgeS005G023082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082E0.g.hi = N3.frac (-23438713517) (549755813888) := by simp only [q11EdgeS005G023082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-46877427034 : Int) * 549755813888 = (-23438713517 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082E0AtanValue.hi))) = q11EdgeS005G023082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082E0.l.lo = N3.frac (-318484144809) (2199023255552) := by simp only [q11EdgeS005G023082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-318484144809 : Int) * 2199023255552 = (-318484144809 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.lo) = q11EdgeS005G023082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082E0.l.hi = N3.frac (-79621036189) (549755813888) := by simp only [q11EdgeS005G023082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-79621036189 : Int) * 549755813888 = (-79621036189 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E0LogValue.hi) = q11EdgeS005G023082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082E0.a.lo = N3.frac (317881292403) (1099511627776) := by simp only [q11EdgeS005G023082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (317881292403 : Int) * 1099511627776 = (317881292403 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082E0AtanValue.lo = q11EdgeS005G023082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082E0.a.hi = N3.frac (317881292405) (1099511627776) := by simp only [q11EdgeS005G023082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (317881292405 : Int) * 1099511627776 = (317881292405 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082E0AtanValue.hi = q11EdgeS005G023082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082E0_exact : edge (q11EdgeS005G023082X) q11EdgeS005G023082Y = q11EdgeS005G023082E0 := by
  rw [q11EdgeS005G023082E0U_exact]
  exact q11EdgeS005G023082E0AtU_exact

end Li2Lean.P0.Q11Data
end
