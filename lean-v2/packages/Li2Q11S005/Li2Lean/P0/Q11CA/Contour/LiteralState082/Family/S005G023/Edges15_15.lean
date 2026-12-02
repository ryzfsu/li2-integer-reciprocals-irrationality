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

def q11EdgeS005G023082E2U : Rat := ((-56475641133062963897159 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082E2LogArgument : Rat := ((3902966371931615341480500068934639449128271281 : Rat) / 1037505046134888753246295861253029182025000000)
def q11EdgeS005G023082E2AtanArgument : Rat := ((-56475641133062963897159 : Rat) / 26710827964350000000000)
theorem q11EdgeS005G023082E2U_exact : q11EdgeS005G023082X - 2 = q11EdgeS005G023082E2U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 1 - (2 : Int) * 32210325147922502045000) * (32210325147922502045000 : Int) = (-56475641133062963897159 : Int) * 32210325147922502045000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X - (2 : Rat)) = N3.frac (-56475641133062963897159) (32210325147922502045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082E2U = N3.frac (-56475641133062963897159) (32210325147922502045000) := by simp only [q11EdgeS005G023082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-56475641133062963897159 : Int) * 32210325147922502045000 = (-56475641133062963897159 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X - (2 : Rat)) = q11EdgeS005G023082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082E2LogArgument_exact : q11EdgeS005G023082E2U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082E2LogArgument := by
  have hBridge1 : q11EdgeS005G023082E2U = N3.frac (-56475641133062963897159) (32210325147922502045000) := by simp only [q11EdgeS005G023082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56475641133062963897159 : Int) * (-56475641133062963897159 : Int) * (1037505046134888753246295861253029182025000000 : Int) = (3189498041390513376609577568934639449128271281 : Int) * 32210325147922502045000 * 32210325147922502045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E2U * q11EdgeS005G023082E2U) = N3.frac (3189498041390513376609577568934639449128271281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2U ^ 2) = (q11EdgeS005G023082E2U * q11EdgeS005G023082E2U) := pow_two q11EdgeS005G023082E2U
  have hBridge8 : (q11EdgeS005G023082E2U ^ 2) = N3.frac (3189498041390513376609577568934639449128271281) (1037505046134888753246295861253029182025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3189498041390513376609577568934639449128271281 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 1037505046134888753246295861253029182025000000) * (1037505046134888753246295861253029182025000000 : Int) = (3902966371931615341480500068934639449128271281 : Int) * 1037505046134888753246295861253029182025000000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082E2U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (3902966371931615341480500068934639449128271281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082E2LogArgument = N3.frac (3902966371931615341480500068934639449128271281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3902966371931615341480500068934639449128271281 : Int) * 1037505046134888753246295861253029182025000000 = (3902966371931615341480500068934639449128271281 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082E2U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082E2AtanArgument_exact : q11EdgeS005G023082E2U / q11EdgeS005G023082Y = q11EdgeS005G023082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G023082E2U = N3.frac (-56475641133062963897159) (32210325147922502045000) := by simp only [q11EdgeS005G023082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56475641133062963897159 : Int) * 6442065029584500409 * (26710827964350000000000 : Int) = (-56475641133062963897159 : Int) * 32210325147922502045000 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E2U / q11EdgeS005G023082Y) = N3.frac (-56475641133062963897159) (26710827964350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082E2AtanArgument = N3.frac (-56475641133062963897159) (26710827964350000000000) := by simp only [q11EdgeS005G023082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-56475641133062963897159 : Int) * 26710827964350000000000 = (-56475641133062963897159 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082E2U / q11EdgeS005G023082Y) = q11EdgeS005G023082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082E2LogK : Int := 2
def q11EdgeS005G023082E2LogDown : Rat := ((64628554771 : Rat) / 68719476736)
def q11EdgeS005G023082E2LogUp : Rat := ((1034056876337 : Rat) / 1099511627776)
def q11EdgeS005G023082E2LogY : Rat := ((-4090921965 : Rat) / 133348031507)
theorem q11EdgeS005G023082E2LogK_exact : logRed q11EdgeS005G023082E2LogArgument = q11EdgeS005G023082E2LogK := by
  have hBridge1 : q11EdgeS005G023082E2LogArgument = N3.frac (3902966371931615341480500068934639449128271281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1037505046134888753246295861253029182025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-433765353889280046915859285549086404444824879 : Int) * 3902966371931615341480500068934639449128271281 + (1631771908817076597078265017640666199138305922 : Int) * 1037505046134888753246295861253029182025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082E2LogArgument.num = (3902966371931615341480500068934639449128271281 : Int) ∧ q11EdgeS005G023082E2LogArgument.den = (1037505046134888753246295861253029182025000000 : Nat) := N3.canonical hInt2 (-433765353889280046915859285549086404444824879) (1631771908817076597078265017640666199138305922) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 3902966371931615341480500068934639449128271281 := by decide +kernel
  have hInt6 : (3902966371931615341480500068934639449128271281 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3902966371931615341480500068934639449128271281 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hInt9 : (1037505046134888753246295861253029182025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1037505046134888753246295861253029182025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4150020184539555012985183445012116728100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3902966371931615341480500068934639449128271281 : Int) * 1 * (4150020184539555012985183445012116728100000000 : Int) = (3902966371931615341480500068934639449128271281 : Int) * 1037505046134888753246295861253029182025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082E2LogArgument / pow2z (2 : Int)) = N3.frac (3902966371931615341480500068934639449128271281) (4150020184539555012985183445012116728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4150020184539555012985183445012116728100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3902966371931615341480500068934639449128271281 : Int) * 3 ≤ (4 : Int) * 4150020184539555012985183445012116728100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4150020184539555012985183445012116728100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4150020184539555012985183445012116728100000000 ≤ (3902966371931615341480500068934639449128271281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 149 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3902966371931615341480500068934639449128271281 : Int) - (Nat.log2 1037505046134888753246295861253029182025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G023082E2LogDown_exact : rdn (q11EdgeS005G023082E2LogArgument / pow2z q11EdgeS005G023082E2LogK) = q11EdgeS005G023082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G023082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G023082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E2LogArgument = N3.frac (3902966371931615341480500068934639449128271281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4150020184539555012985183445012116728100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3902966371931615341480500068934639449128271281 : Int) * 1 * (4150020184539555012985183445012116728100000000 : Int) = (3902966371931615341480500068934639449128271281 : Int) * 1037505046134888753246295861253029182025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E2LogArgument / pow2z q11EdgeS005G023082E2LogK) = N3.frac (3902966371931615341480500068934639449128271281) (4150020184539555012985183445012116728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4150020184539555012985183445012116728100000000 : Nat) := by decide +kernel
  have hInt17 : (1034056876336 : Int) * 4150020184539555012985183445012116728100000000 ≤ (3902966371931615341480500068934639449128271281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3902966371931615341480500068934639449128271281 : Int) * 1099511627776 < ((1034056876336 : Int)+1) * 4150020184539555012985183445012116728100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082E2LogArgument / pow2z q11EdgeS005G023082E2LogK)) = N3.frac (1034056876336) 1099511627776 := root129_rdn_cert (1034056876336 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082E2LogDown = N3.frac (64628554771) (68719476736) := by simp only [q11EdgeS005G023082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1034056876336 : Int) * 68719476736 = (64628554771 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082E2LogArgument / pow2z q11EdgeS005G023082E2LogK)) = q11EdgeS005G023082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082E2LogUp_exact : rup (q11EdgeS005G023082E2LogArgument / pow2z q11EdgeS005G023082E2LogK) = q11EdgeS005G023082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G023082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G023082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E2LogArgument = N3.frac (3902966371931615341480500068934639449128271281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4150020184539555012985183445012116728100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3902966371931615341480500068934639449128271281 : Int) * 1 * (4150020184539555012985183445012116728100000000 : Int) = (3902966371931615341480500068934639449128271281 : Int) * 1037505046134888753246295861253029182025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E2LogArgument / pow2z q11EdgeS005G023082E2LogK) = N3.frac (3902966371931615341480500068934639449128271281) (4150020184539555012985183445012116728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4150020184539555012985183445012116728100000000 : Nat) := by decide +kernel
  have hInt17 : ((1034056876337 : Int)-1) * 4150020184539555012985183445012116728100000000 < (3902966371931615341480500068934639449128271281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3902966371931615341480500068934639449128271281 : Int) * 1099511627776 ≤ (1034056876337 : Int) * 4150020184539555012985183445012116728100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082E2LogArgument / pow2z q11EdgeS005G023082E2LogK)) = N3.frac (1034056876337) 1099511627776 := root129_rup_cert (1034056876337 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082E2LogUp = N3.frac (1034056876337) (1099511627776) := by simp only [q11EdgeS005G023082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1034056876337 : Int) * 1099511627776 = (1034056876337 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082E2LogArgument / pow2z q11EdgeS005G023082E2LogK)) = q11EdgeS005G023082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082E2LogY_exact : logCoordinate q11EdgeS005G023082E2LogDown = q11EdgeS005G023082E2LogY := by
  have hBridge1 : q11EdgeS005G023082E2LogDown = N3.frac (64628554771) (68719476736) := by simp only [q11EdgeS005G023082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((64628554771 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-4090921965 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082E2LogDown - (1 : Rat)) = N3.frac (-4090921965) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((64628554771 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (133348031507 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082E2LogDown + (1 : Rat)) = N3.frac (133348031507) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-4090921965 : Int) * 68719476736 * (133348031507 : Int) = (-4090921965 : Int) * 68719476736 * (133348031507 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082E2LogDown - (1 : Rat)) / (q11EdgeS005G023082E2LogDown + (1 : Rat))) = N3.frac (-4090921965) (133348031507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082E2LogDown = ((q11EdgeS005G023082E2LogDown - (1 : Rat)) / (q11EdgeS005G023082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082E2LogDown = N3.frac (-4090921965) (133348031507) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-4090921965 : Int) * 133348031507 = (-4090921965 : Int) * 133348031507 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082E2LogDown = q11EdgeS005G023082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082E2LogH0 : Rat := ((136928269414562115255474288220773542867242007911320049462944913563873024316109973863839844927239652455175660909948 : Rat) / 136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173)
def q11EdgeS005G023082E2LogH1 : Rat := ((7702450931709596769593886917718884197747961800412520618698847233517612804661195623765122957 : Rat) / 23094302589585914715523958064349553849831864032191344967677782586166951953293090977465785031)
def q11EdgeS005G023082E2LogH2 : Rat := ((433213973124177255882264542458855066960631644328876820775343587434848 : Rat) / 2164613603469227941972709467692696676531567294245154747250959410399865)
def q11EdgeS005G023082E2LogH3 : Rat := ((3480624420829673049951459695998835686902515111 : Rat) / 24346534999174697296715264254911895872995470877)
def q11EdgeS005G023082E2LogH4 : Rat := ((195749293357423986752564 : Rat) / 1760388053172394604413851)
def q11EdgeS005G023082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082E2LogP1 : Rat := ((16735642523719461225 : Rat) / 17781697506791864691049)
def q11EdgeS005G023082E2LogP2 : Rat := ((280081730681727097271036965804278500625 : Rat) / 316188766223048016840457977336518128220720401)
def q11EdgeS005G023082E2LogP3 : Rat := ((4687347722114053733226918963737294582832261397175825765625 : Rat) / 5622372996023968680448596019981030328653421543493908434418076390649)
def q11EdgeS005G023082E2LogP4 : Rat := ((78445775861671510047852459706420224542051304153577504545165112817598125390625 : Rat) / 99975335885653310456813671274240492856414995810352142717219838035354770360576151417600801)
def q11EdgeS005G023082E2LogP5 : Rat := ((1312840462316755383411975004659538145232806242554017502941471495678795089907442084398117666015625 : Rat) / 1777731180858600710194180240680274852729661241129809697311639186135658302363939696756116504117238207664679930249)
def q11EdgeS005G023082E2LogP6 : Rat := ((21971228668007808297266596881568213937420433909410290136169128504612166041642244003721686291186228856107617431640625 : Rat) / 31611078106419537739408453355351289613261640891467978889966676068546150382814135275946286065837182311872795969784427535750095254641201)
theorem q11EdgeS005G023082E2LogH6_exact : hsum (q11EdgeS005G023082E2LogY ^ 2) 6 0 = q11EdgeS005G023082E2LogH6 := by
  have hBridge1 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge8 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082E2LogH5_exact : hsum (q11EdgeS005G023082E2LogY ^ 2) 5 1 = q11EdgeS005G023082E2LogH5 := by
  have hBridge1 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge8 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16735642523719461225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 17781697506791864691049 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH6)) = q11EdgeS005G023082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082E2LogY ^ 2) 5 0 q11EdgeS005G023082E2LogH6 q11EdgeS005G023082E2LogH5 q11EdgeS005G023082E2LogH6_exact hBridge32
theorem q11EdgeS005G023082E2LogH4_exact : hsum (q11EdgeS005G023082E2LogY ^ 2) 4 2 = q11EdgeS005G023082E2LogH4 := by
  have hBridge1 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge8 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E2LogH4 = N3.frac (195749293357423986752564) (1760388053172394604413851) := by simp only [q11EdgeS005G023082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (195598672574710511601539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16735642523719461225 : Int) * (1 : Int) * (195598672574710511601539 : Int) = (16735642523719461225 : Int) * 17781697506791864691049 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH5) = N3.frac (16735642523719461225) (195598672574710511601539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (195598672574710511601539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1760388053172394604413851 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 195598672574710511601539 + (16735642523719461225 : Int) * 9) * (1760388053172394604413851 : Int) = (195749293357423986752564 : Int) * 9 * 195598672574710511601539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH5)) = N3.frac (195749293357423986752564) (1760388053172394604413851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1760388053172394604413851 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1760388053172394604413851 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (195749293357423986752564 : Int) * 1760388053172394604413851 = (195749293357423986752564 : Int) * 1760388053172394604413851 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH5)) = q11EdgeS005G023082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082E2LogY ^ 2) 4 1 q11EdgeS005G023082E2LogH5 q11EdgeS005G023082E2LogH4 q11EdgeS005G023082E2LogH5_exact hBridge32
theorem q11EdgeS005G023082E2LogH3_exact : hsum (q11EdgeS005G023082E2LogY ^ 2) 3 3 = q11EdgeS005G023082E2LogH3 := by
  have hBridge1 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge8 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E2LogH3 = N3.frac (3480624420829673049951459695998835686902515111) (24346534999174697296715264254911895872995470877) := by simp only [q11EdgeS005G023082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082E2LogH4 = N3.frac (195749293357423986752564) (1760388053172394604413851) := by simp only [q11EdgeS005G023082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1760388053172394604413851 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3478076428453528185245037750701699410427924411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16735642523719461225 : Int) * (195749293357423986752564 : Int) * (3478076428453528185245037750701699410427924411 : Int) = (363998910877837815203135042448039496370100 : Int) * 17781697506791864691049 * 1760388053172394604413851 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH4) = N3.frac (363998910877837815203135042448039496370100) (3478076428453528185245037750701699410427924411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3478076428453528185245037750701699410427924411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24346534999174697296715264254911895872995470877 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3478076428453528185245037750701699410427924411 + (363998910877837815203135042448039496370100 : Int) * 7) * (24346534999174697296715264254911895872995470877 : Int) = (3480624420829673049951459695998835686902515111 : Int) * 7 * 3478076428453528185245037750701699410427924411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH4)) = N3.frac (3480624420829673049951459695998835686902515111) (24346534999174697296715264254911895872995470877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24346534999174697296715264254911895872995470877 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24346534999174697296715264254911895872995470877 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3480624420829673049951459695998835686902515111 : Int) * 24346534999174697296715264254911895872995470877 = (3480624420829673049951459695998835686902515111 : Int) * 24346534999174697296715264254911895872995470877 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH4)) = q11EdgeS005G023082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082E2LogY ^ 2) 3 2 q11EdgeS005G023082E2LogH4 q11EdgeS005G023082E2LogH3 q11EdgeS005G023082E2LogH4_exact hBridge32
theorem q11EdgeS005G023082E2LogH2_exact : hsum (q11EdgeS005G023082E2LogY ^ 2) 2 4 = q11EdgeS005G023082E2LogH2 := by
  have hBridge1 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge8 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E2LogH2 = N3.frac (433213973124177255882264542458855066960631644328876820775343587434848) (2164613603469227941972709467692696676531567294245154747250959410399865) := by simp only [q11EdgeS005G023082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082E2LogH3 = N3.frac (3480624420829673049951459695998835686902515111) (24346534999174697296715264254911895872995470877) := by simp only [q11EdgeS005G023082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24346534999174697296715264254911895872995470877 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (432922720693845588394541893538539335306313458849030949450191882079973 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16735642523719461225 : Int) * (3480624420829673049951459695998835686902515111 : Int) * (432922720693845588394541893538539335306313458849030949450191882079973 : Int) = (58250486066333497544529784063146330863637095969174265030341070975 : Int) * 17781697506791864691049 * 24346534999174697296715264254911895872995470877 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH3) = N3.frac (58250486066333497544529784063146330863637095969174265030341070975) (432922720693845588394541893538539335306313458849030949450191882079973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (432922720693845588394541893538539335306313458849030949450191882079973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2164613603469227941972709467692696676531567294245154747250959410399865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 432922720693845588394541893538539335306313458849030949450191882079973 + (58250486066333497544529784063146330863637095969174265030341070975 : Int) * 5) * (2164613603469227941972709467692696676531567294245154747250959410399865 : Int) = (433213973124177255882264542458855066960631644328876820775343587434848 : Int) * 5 * 432922720693845588394541893538539335306313458849030949450191882079973 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH3)) = N3.frac (433213973124177255882264542458855066960631644328876820775343587434848) (2164613603469227941972709467692696676531567294245154747250959410399865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2164613603469227941972709467692696676531567294245154747250959410399865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2164613603469227941972709467692696676531567294245154747250959410399865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (433213973124177255882264542458855066960631644328876820775343587434848 : Int) * 2164613603469227941972709467692696676531567294245154747250959410399865 = (433213973124177255882264542458855066960631644328876820775343587434848 : Int) * 2164613603469227941972709467692696676531567294245154747250959410399865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH3)) = q11EdgeS005G023082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082E2LogY ^ 2) 2 3 q11EdgeS005G023082E2LogH3 q11EdgeS005G023082E2LogH2 q11EdgeS005G023082E2LogH3_exact hBridge32
theorem q11EdgeS005G023082E2LogH1_exact : hsum (q11EdgeS005G023082E2LogY ^ 2) 1 5 = q11EdgeS005G023082E2LogH1 := by
  have hBridge1 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge8 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E2LogH1 = N3.frac (7702450931709596769593886917718884197747961800412520618698847233517612804661195623765122957) (23094302589585914715523958064349553849831864032191344967677782586166951953293090977465785031) := by simp only [q11EdgeS005G023082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082E2LogH2 = N3.frac (433213973124177255882264542458855066960631644328876820775343587434848) (2164613603469227941972709467692696676531567294245154747250959410399865) := by simp only [q11EdgeS005G023082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2164613603469227941972709467692696676531567294245154747250959410399865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7698100863195304905174652688116517949943954677397114989225927528722317317764363659155261677 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16735642523719461225 : Int) * (433213973124177255882264542458855066960631644328876820775343587434848 : Int) * (7698100863195304905174652688116517949943954677397114989225927528722317317764363659155261677 : Int) = (1450022838097288139744743200788749268002374338468543157639901598431828965610654869953760 : Int) * 17781697506791864691049 * 2164613603469227941972709467692696676531567294245154747250959410399865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH2) = N3.frac (1450022838097288139744743200788749268002374338468543157639901598431828965610654869953760) (7698100863195304905174652688116517949943954677397114989225927528722317317764363659155261677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7698100863195304905174652688116517949943954677397114989225927528722317317764363659155261677 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23094302589585914715523958064349553849831864032191344967677782586166951953293090977465785031 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7698100863195304905174652688116517949943954677397114989225927528722317317764363659155261677 + (1450022838097288139744743200788749268002374338468543157639901598431828965610654869953760 : Int) * 3) * (23094302589585914715523958064349553849831864032191344967677782586166951953293090977465785031 : Int) = (7702450931709596769593886917718884197747961800412520618698847233517612804661195623765122957 : Int) * 3 * 7698100863195304905174652688116517949943954677397114989225927528722317317764363659155261677 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH2)) = N3.frac (7702450931709596769593886917718884197747961800412520618698847233517612804661195623765122957) (23094302589585914715523958064349553849831864032191344967677782586166951953293090977465785031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23094302589585914715523958064349553849831864032191344967677782586166951953293090977465785031 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23094302589585914715523958064349553849831864032191344967677782586166951953293090977465785031 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7702450931709596769593886917718884197747961800412520618698847233517612804661195623765122957 : Int) * 23094302589585914715523958064349553849831864032191344967677782586166951953293090977465785031 = (7702450931709596769593886917718884197747961800412520618698847233517612804661195623765122957 : Int) * 23094302589585914715523958064349553849831864032191344967677782586166951953293090977465785031 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH2)) = q11EdgeS005G023082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082E2LogY ^ 2) 1 4 q11EdgeS005G023082E2LogH2 q11EdgeS005G023082E2LogH1 q11EdgeS005G023082E2LogH2_exact hBridge32
theorem q11EdgeS005G023082E2LogH0_exact : hsum (q11EdgeS005G023082E2LogY ^ 2) 0 6 = q11EdgeS005G023082E2LogH0 := by
  have hBridge1 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge8 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082E2LogH0 = N3.frac (136928269414562115255474288220773542867242007911320049462944913563873024316109973863839844927239652455175660909948) (136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173) := by simp only [q11EdgeS005G023082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082E2LogH1 = N3.frac (7702450931709596769593886917718884197747961800412520618698847233517612804661195623765122957) (23094302589585914715523958064349553849831864032191344967677782586166951953293090977465785031) := by simp only [q11EdgeS005G023082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23094302589585914715523958064349553849831864032191344967677782586166951953293090977465785031 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16735642523719461225 : Int) * (7702450931709596769593886917718884197747961800412520618698847233517612804661195623765122957 : Int) * (136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 : Int) = (42968488449860570522409688392379207058092344324702769948696231427335034086617213618874110212310464995306280775 : Int) * 17781697506791864691049 * 23094302589585914715523958064349553849831864032191344967677782586166951953293090977465785031 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH1) = N3.frac (42968488449860570522409688392379207058092344324702769948696231427335034086617213618874110212310464995306280775) (136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 + (42968488449860570522409688392379207058092344324702769948696231427335034086617213618874110212310464995306280775 : Int) * 1) * (136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 : Int) = (136928269414562115255474288220773542867242007911320049462944913563873024316109973863839844927239652455175660909948 : Int) * 1 * 136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH1)) = N3.frac (136928269414562115255474288220773542867242007911320049462944913563873024316109973863839844927239652455175660909948) (136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (136928269414562115255474288220773542867242007911320049462944913563873024316109973863839844927239652455175660909948 : Int) * 136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 = (136928269414562115255474288220773542867242007911320049462944913563873024316109973863839844927239652455175660909948 : Int) * 136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082E2LogY ^ 2) * q11EdgeS005G023082E2LogH1)) = q11EdgeS005G023082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082E2LogY ^ 2) 0 5 q11EdgeS005G023082E2LogH1 q11EdgeS005G023082E2LogH0 q11EdgeS005G023082E2LogH1_exact hBridge32
theorem q11EdgeS005G023082E2LogP0_exact : (q11EdgeS005G023082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082E2LogP0 := by
  have hBridge1 : q11EdgeS005G023082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082E2LogP1_exact : (q11EdgeS005G023082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082E2LogP1 := by
  have hBridge1 : q11EdgeS005G023082E2LogP1 = N3.frac (16735642523719461225) (17781697506791864691049) := by simp only [q11EdgeS005G023082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge10 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (16735642523719461225 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 1 * 17781697506791864691049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E2LogP0 * (q11EdgeS005G023082E2LogY ^ 2)) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16735642523719461225 : Int) * 17781697506791864691049 = (16735642523719461225 : Int) * 17781697506791864691049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082E2LogP0 * (q11EdgeS005G023082E2LogY ^ 2)) = q11EdgeS005G023082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E2LogY ^ 2) 0 q11EdgeS005G023082E2LogP0 q11EdgeS005G023082E2LogP1 q11EdgeS005G023082E2LogP0_exact hBridge19
theorem q11EdgeS005G023082E2LogP2_exact : (q11EdgeS005G023082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082E2LogP2 := by
  have hBridge1 : q11EdgeS005G023082E2LogP2 = N3.frac (280081730681727097271036965804278500625) (316188766223048016840457977336518128220720401) := by simp only [q11EdgeS005G023082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E2LogP1 = N3.frac (16735642523719461225) (17781697506791864691049) := by simp only [q11EdgeS005G023082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge10 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge9.trans hBridge8
  have hInt11 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (316188766223048016840457977336518128220720401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16735642523719461225 : Int) * (16735642523719461225 : Int) * (316188766223048016840457977336518128220720401 : Int) = (280081730681727097271036965804278500625 : Int) * 17781697506791864691049 * 17781697506791864691049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E2LogP1 * (q11EdgeS005G023082E2LogY ^ 2)) = N3.frac (280081730681727097271036965804278500625) (316188766223048016840457977336518128220720401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (316188766223048016840457977336518128220720401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (316188766223048016840457977336518128220720401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (280081730681727097271036965804278500625 : Int) * 316188766223048016840457977336518128220720401 = (280081730681727097271036965804278500625 : Int) * 316188766223048016840457977336518128220720401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082E2LogP1 * (q11EdgeS005G023082E2LogY ^ 2)) = q11EdgeS005G023082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E2LogY ^ 2) 1 q11EdgeS005G023082E2LogP1 q11EdgeS005G023082E2LogP2 q11EdgeS005G023082E2LogP1_exact hBridge19
theorem q11EdgeS005G023082E2LogP3_exact : (q11EdgeS005G023082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082E2LogP3 := by
  have hBridge1 : q11EdgeS005G023082E2LogP3 = N3.frac (4687347722114053733226918963737294582832261397175825765625) (5622372996023968680448596019981030328653421543493908434418076390649) := by simp only [q11EdgeS005G023082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E2LogP2 = N3.frac (280081730681727097271036965804278500625) (316188766223048016840457977336518128220720401) := by simp only [q11EdgeS005G023082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge10 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge9.trans hBridge8
  have hInt11 : (316188766223048016840457977336518128220720401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5622372996023968680448596019981030328653421543493908434418076390649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (280081730681727097271036965804278500625 : Int) * (16735642523719461225 : Int) * (5622372996023968680448596019981030328653421543493908434418076390649 : Int) = (4687347722114053733226918963737294582832261397175825765625 : Int) * 316188766223048016840457977336518128220720401 * 17781697506791864691049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E2LogP2 * (q11EdgeS005G023082E2LogY ^ 2)) = N3.frac (4687347722114053733226918963737294582832261397175825765625) (5622372996023968680448596019981030328653421543493908434418076390649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5622372996023968680448596019981030328653421543493908434418076390649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5622372996023968680448596019981030328653421543493908434418076390649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4687347722114053733226918963737294582832261397175825765625 : Int) * 5622372996023968680448596019981030328653421543493908434418076390649 = (4687347722114053733226918963737294582832261397175825765625 : Int) * 5622372996023968680448596019981030328653421543493908434418076390649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082E2LogP2 * (q11EdgeS005G023082E2LogY ^ 2)) = q11EdgeS005G023082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E2LogY ^ 2) 2 q11EdgeS005G023082E2LogP2 q11EdgeS005G023082E2LogP3 q11EdgeS005G023082E2LogP2_exact hBridge19
theorem q11EdgeS005G023082E2LogP4_exact : (q11EdgeS005G023082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082E2LogP4 := by
  have hBridge1 : q11EdgeS005G023082E2LogP4 = N3.frac (78445775861671510047852459706420224542051304153577504545165112817598125390625) (99975335885653310456813671274240492856414995810352142717219838035354770360576151417600801) := by simp only [q11EdgeS005G023082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E2LogP3 = N3.frac (4687347722114053733226918963737294582832261397175825765625) (5622372996023968680448596019981030328653421543493908434418076390649) := by simp only [q11EdgeS005G023082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge10 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge9.trans hBridge8
  have hInt11 : (5622372996023968680448596019981030328653421543493908434418076390649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (99975335885653310456813671274240492856414995810352142717219838035354770360576151417600801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4687347722114053733226918963737294582832261397175825765625 : Int) * (16735642523719461225 : Int) * (99975335885653310456813671274240492856414995810352142717219838035354770360576151417600801 : Int) = (78445775861671510047852459706420224542051304153577504545165112817598125390625 : Int) * 5622372996023968680448596019981030328653421543493908434418076390649 * 17781697506791864691049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E2LogP3 * (q11EdgeS005G023082E2LogY ^ 2)) = N3.frac (78445775861671510047852459706420224542051304153577504545165112817598125390625) (99975335885653310456813671274240492856414995810352142717219838035354770360576151417600801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (99975335885653310456813671274240492856414995810352142717219838035354770360576151417600801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (99975335885653310456813671274240492856414995810352142717219838035354770360576151417600801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78445775861671510047852459706420224542051304153577504545165112817598125390625 : Int) * 99975335885653310456813671274240492856414995810352142717219838035354770360576151417600801 = (78445775861671510047852459706420224542051304153577504545165112817598125390625 : Int) * 99975335885653310456813671274240492856414995810352142717219838035354770360576151417600801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082E2LogP3 * (q11EdgeS005G023082E2LogY ^ 2)) = q11EdgeS005G023082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E2LogY ^ 2) 3 q11EdgeS005G023082E2LogP3 q11EdgeS005G023082E2LogP4 q11EdgeS005G023082E2LogP3_exact hBridge19
theorem q11EdgeS005G023082E2LogP5_exact : (q11EdgeS005G023082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082E2LogP5 := by
  have hBridge1 : q11EdgeS005G023082E2LogP5 = N3.frac (1312840462316755383411975004659538145232806242554017502941471495678795089907442084398117666015625) (1777731180858600710194180240680274852729661241129809697311639186135658302363939696756116504117238207664679930249) := by simp only [q11EdgeS005G023082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E2LogP4 = N3.frac (78445775861671510047852459706420224542051304153577504545165112817598125390625) (99975335885653310456813671274240492856414995810352142717219838035354770360576151417600801) := by simp only [q11EdgeS005G023082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge10 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge9.trans hBridge8
  have hInt11 : (99975335885653310456813671274240492856414995810352142717219838035354770360576151417600801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1777731180858600710194180240680274852729661241129809697311639186135658302363939696756116504117238207664679930249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (78445775861671510047852459706420224542051304153577504545165112817598125390625 : Int) * (16735642523719461225 : Int) * (1777731180858600710194180240680274852729661241129809697311639186135658302363939696756116504117238207664679930249 : Int) = (1312840462316755383411975004659538145232806242554017502941471495678795089907442084398117666015625 : Int) * 99975335885653310456813671274240492856414995810352142717219838035354770360576151417600801 * 17781697506791864691049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E2LogP4 * (q11EdgeS005G023082E2LogY ^ 2)) = N3.frac (1312840462316755383411975004659538145232806242554017502941471495678795089907442084398117666015625) (1777731180858600710194180240680274852729661241129809697311639186135658302363939696756116504117238207664679930249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1777731180858600710194180240680274852729661241129809697311639186135658302363939696756116504117238207664679930249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1777731180858600710194180240680274852729661241129809697311639186135658302363939696756116504117238207664679930249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1312840462316755383411975004659538145232806242554017502941471495678795089907442084398117666015625 : Int) * 1777731180858600710194180240680274852729661241129809697311639186135658302363939696756116504117238207664679930249 = (1312840462316755383411975004659538145232806242554017502941471495678795089907442084398117666015625 : Int) * 1777731180858600710194180240680274852729661241129809697311639186135658302363939696756116504117238207664679930249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082E2LogP4 * (q11EdgeS005G023082E2LogY ^ 2)) = q11EdgeS005G023082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E2LogY ^ 2) 4 q11EdgeS005G023082E2LogP4 q11EdgeS005G023082E2LogP5 q11EdgeS005G023082E2LogP4_exact hBridge19
theorem q11EdgeS005G023082E2LogP6_exact : (q11EdgeS005G023082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082E2LogP6 := by
  have hBridge1 : q11EdgeS005G023082E2LogP6 = N3.frac (21971228668007808297266596881568213937420433909410290136169128504612166041642244003721686291186228856107617431640625) (31611078106419537739408453355351289613261640891467978889966676068546150382814135275946286065837182311872795969784427535750095254641201) := by simp only [q11EdgeS005G023082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082E2LogP5 = N3.frac (1312840462316755383411975004659538145232806242554017502941471495678795089907442084398117666015625) (1777731180858600710194180240680274852729661241129809697311639186135658302363939696756116504117238207664679930249) := by simp only [q11EdgeS005G023082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge10 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge9.trans hBridge8
  have hInt11 : (1777731180858600710194180240680274852729661241129809697311639186135658302363939696756116504117238207664679930249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (31611078106419537739408453355351289613261640891467978889966676068546150382814135275946286065837182311872795969784427535750095254641201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1312840462316755383411975004659538145232806242554017502941471495678795089907442084398117666015625 : Int) * (16735642523719461225 : Int) * (31611078106419537739408453355351289613261640891467978889966676068546150382814135275946286065837182311872795969784427535750095254641201 : Int) = (21971228668007808297266596881568213937420433909410290136169128504612166041642244003721686291186228856107617431640625 : Int) * 1777731180858600710194180240680274852729661241129809697311639186135658302363939696756116504117238207664679930249 * 17781697506791864691049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082E2LogP5 * (q11EdgeS005G023082E2LogY ^ 2)) = N3.frac (21971228668007808297266596881568213937420433909410290136169128504612166041642244003721686291186228856107617431640625) (31611078106419537739408453355351289613261640891467978889966676068546150382814135275946286065837182311872795969784427535750095254641201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31611078106419537739408453355351289613261640891467978889966676068546150382814135275946286065837182311872795969784427535750095254641201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (31611078106419537739408453355351289613261640891467978889966676068546150382814135275946286065837182311872795969784427535750095254641201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21971228668007808297266596881568213937420433909410290136169128504612166041642244003721686291186228856107617431640625 : Int) * 31611078106419537739408453355351289613261640891467978889966676068546150382814135275946286065837182311872795969784427535750095254641201 = (21971228668007808297266596881568213937420433909410290136169128504612166041642244003721686291186228856107617431640625 : Int) * 31611078106419537739408453355351289613261640891467978889966676068546150382814135275946286065837182311872795969784427535750095254641201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082E2LogP5 * (q11EdgeS005G023082E2LogY ^ 2)) = q11EdgeS005G023082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E2LogY ^ 2) 5 q11EdgeS005G023082E2LogP5 q11EdgeS005G023082E2LogP6 q11EdgeS005G023082E2LogP5_exact hBridge19
def q11EdgeS005G023082E2LogPositive : QI := ⟨((1456762785719 : Rat) / 1099511627776), ((1456762785721 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G023082E2LogPositive_exact : logPos q11EdgeS005G023082E2LogArgument q11EdgeS005G023082E2LogK = q11EdgeS005G023082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082E2LogArgument q11EdgeS005G023082E2LogK q11EdgeS005G023082E2LogDown q11EdgeS005G023082E2LogUp q11EdgeS005G023082E2LogY q11EdgeS005G023082E2LogH0 q11EdgeS005G023082E2LogP6 q11EdgeS005G023082E2LogPositive
    q11EdgeS005G023082E2LogDown_exact q11EdgeS005G023082E2LogUp_exact q11EdgeS005G023082E2LogY_exact q11EdgeS005G023082E2LogH0_exact q11EdgeS005G023082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082E2LogDown = N3.frac (64628554771) (68719476736) := by simp only [q11EdgeS005G023082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082E2LogUp = N3.frac (1034056876337) (1099511627776) := by simp only [q11EdgeS005G023082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082E2LogY = N3.frac (-4090921965) (133348031507) := by simp only [q11EdgeS005G023082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082E2LogH0 = N3.frac (136928269414562115255474288220773542867242007911320049462944913563873024316109973863839844927239652455175660909948) (136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173) := by simp only [q11EdgeS005G023082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082E2LogP6 = N3.frac (21971228668007808297266596881568213937420433909410290136169128504612166041642244003721686291186228856107617431640625) (31611078106419537739408453355351289613261640891467978889966676068546150382814135275946286065837182311872795969784427535750095254641201) := by simp only [q11EdgeS005G023082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (64628554771 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (133348031507 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-4090921965 : Int) * 1 < (0 : Int) * 133348031507 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G023082E2LogY) = N3.frac (4090921965) (133348031507) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4090921965) (133348031507))
  have hInt18 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-4090921965 : Int) * (136928269414562115255474288220773542867242007911320049462944913563873024316109973863839844927239652455175660909948 : Int) * (18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711 : Int) = (-560162864977469848155481352175103255806469409135122962492847800483474585645753395435158340855038521047844289149898160207820 : Int) * 133348031507 * 136885300926112254684951878532381163660183915566995346692996217332445689282023356650220970817027341990180354629173 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogH0) = N3.frac (-560162864977469848155481352175103255806469409135122962492847800483474585645753395435158340855038521047844289149898160207820) (18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-560162864977469848155481352175103255806469409135122962492847800483474585645753395435158340855038521047844289149898160207820 : Int) * (18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711 : Int) = (-1120325729954939696310962704350206511612938818270245924985695600966949171291506790870316681710077042095688578299796320415640 : Int) * 1 * 18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogH0)) = N3.frac (-1120325729954939696310962704350206511612938818270245924985695600966949171291506790870316681710077042095688578299796320415640) (18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (31611078106419537739408453355351289613261640891467978889966676068546150382814135275946286065837182311872795969784427535750095254641201 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4215275039305070417435013993571523634402295134629991616500887206568554952931059422101845493546891663255716697154996463035162070894146058928319907 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4090921965 : Int) * (21971228668007808297266596881568213937420433909410290136169128504612166041642244003721686291186228856107617431640625 : Int) * (4215275039305070417435013993571523634402295134629991616500887206568554952931059422101845493546891663255716697154996463035162070894146058928319907 : Int) = (89882581955990835754797170643607910042412388519837376115077128754425513865981360666714588195453129532967476554915518798828125 : Int) * 133348031507 * 31611078106419537739408453355351289613261640891467978889966676068546150382814135275946286065837182311872795969784427535750095254641201 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G023082E2LogY) * q11EdgeS005G023082E2LogP6) = N3.frac (89882581955990835754797170643607910042412388519837376115077128754425513865981360666714588195453129532967476554915518798828125) (4215275039305070417435013993571523634402295134629991616500887206568554952931059422101845493546891663255716697154996463035162070894146058928319907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (133348031507 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-4090921965 : Int) * (-4090921965 : Int) * (17781697506791864691049 : Int) = (16735642523719461225 : Int) * 133348031507 * 133348031507 := by decide +kernel
  have hBridge37 : (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) = N3.frac (16735642523719461225) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G023082E2LogY ^ 2) = (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogY) := pow_two q11EdgeS005G023082E2LogY
  have hBridge39 : (q11EdgeS005G023082E2LogY ^ 2) = N3.frac (16735642523719461225) (17781697506791864691049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 17781697506791864691049 - (16735642523719461225 : Int) * 1) * (17781697506791864691049 : Int) = (17764961864268145229824 : Int) * 1 * 17781697506791864691049 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G023082E2LogY ^ 2)) = N3.frac (17764961864268145229824) (17781697506791864691049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4215275039305070417435013993571523634402295134629991616500887206568554952931059422101845493546891663255716697154996463035162070894146058928319907 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (17781697506791864691049 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4211307738873262835955830256123767448766013785837043557944398940175880389022260292804676522771495459836902554121293137454332748453043034214367232 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (17764961864268145229824 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (89882581955990835754797170643607910042412388519837376115077128754425513865981360666714588195453129532967476554915518798828125 : Int) * 17781697506791864691049 * (4211307738873262835955830256123767448766013785837043557944398940175880389022260292804676522771495459836902554121293137454332748453043034214367232 : Int) = (89882581955990835754797170643607910042412388519837376115077128754425513865981360666714588195453129532967476554915518798828125 : Int) * 4215275039305070417435013993571523634402295134629991616500887206568554952931059422101845493546891663255716697154996463035162070894146058928319907 * (17764961864268145229824 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G023082E2LogY) * q11EdgeS005G023082E2LogP6) / ((1 : Rat) - (q11EdgeS005G023082E2LogY ^ 2))) = N3.frac (89882581955990835754797170643607910042412388519837376115077128754425513865981360666714588195453129532967476554915518798828125) (4211307738873262835955830256123767448766013785837043557944398940175880389022260292804676522771495459836902554121293137454332748453043034214367232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4211307738873262835955830256123767448766013785837043557944398940175880389022260292804676522771495459836902554121293137454332748453043034214367232 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2105653869436631417977915128061883724383006892918521778972199470087940194511130146402338261385747729918451277060646568727166374226521517107183616 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (89882581955990835754797170643607910042412388519837376115077128754425513865981360666714588195453129532967476554915518798828125 : Int) * (2105653869436631417977915128061883724383006892918521778972199470087940194511130146402338261385747729918451277060646568727166374226521517107183616 : Int) = (89882581955990835754797170643607910042412388519837376115077128754425513865981360666714588195453129532967476554915518798828125 : Int) * 1 * 4211307738873262835955830256123767448766013785837043557944398940175880389022260292804676522771495459836902554121293137454332748453043034214367232 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G023082E2LogY) * q11EdgeS005G023082E2LogP6) / ((1 : Rat) - (q11EdgeS005G023082E2LogY ^ 2)))) = N3.frac (89882581955990835754797170643607910042412388519837376115077128754425513865981360666714588195453129532967476554915518798828125) (2105653869436631417977915128061883724383006892918521778972199470087940194511130146402338261385747729918451277060646568727166374226521517107183616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G023082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G023082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G023082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G023082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1034056876337 : Int) * 68719476736 - (64628554771 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeS005G023082E2LogUp - q11EdgeS005G023082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1034056876336 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (64628554771 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (1034056876336 : Int) = (1 : Int) * 1099511627776 * (64628554771 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082E2LogUp - q11EdgeS005G023082E2LogDown) / q11EdgeS005G023082E2LogDown) = N3.frac (1) (1034056876336) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2105653869436631417977915128061883724383006892918521778972199470087940194511130146402338261385747729918451277060646568727166374226521517107183616 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (14739577086056419925845405896433186070681048250429652452805396290615581361577911024816367829700234109429158939424525981090164619585650619750285312 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1120325729954939696310962704350206511612938818270245924985695600966949171291506790870316681710077042095688578299796320415640 : Int) * 2105653869436631417977915128061883724383006892918521778972199470087940194511130146402338261385747729918451277060646568727166374226521517107183616 - (89882581955990835754797170643607910042412388519837376115077128754425513865981360666714588195453129532967476554915518798828125 : Int) * 18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711) * (14739577086056419925845405896433186070681048250429652452805396290615581361577911024816367829700234109429158939424525981090164619585650619750285312 : Int) = (-904661084918539825343746337052803552040717009285912557007314590565529922044349453511537081221856921436485749100251639802549605550917783001071755 : Int) * 18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711 * 2105653869436631417977915128061883724383006892918521778972199470087940194511130146402338261385747729918451277060646568727166374226521517107183616 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082E2LogY) * q11EdgeS005G023082E2LogP6) / ((1 : Rat) - (q11EdgeS005G023082E2LogY ^ 2))))) = N3.frac (-904661084918539825343746337052803552040717009285912557007314590565529922044349453511537081221856921436485749100251639802549605550917783001071755) (14739577086056419925845405896433186070681048250429652452805396290615581361577911024816367829700234109429158939424525981090164619585650619750285312) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G023082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14739577086056419925845405896433186070681048250429652452805396290615581361577911024816367829700234109429158939424525981090164619585650619750285312 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (7028378050831041300699904392448990855541729092802835680391977448756972008503871452720817484712712340082721204483283033890802678864312467456000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-904661084918539825343746337052803552040717009285912557007314590565529922044349453511537081221856921436485749100251639802549605550917783001071755 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14739577086056419925845405896433186070681048250429652452805396290615581361577911024816367829700234109429158939424525981090164619585650619750285312) * (7028378050831041300699904392448990855541729092802835680391977448756972008503871452720817484712712340082721204483283033890802678864312467456000000000000000000000 : Int) = (9312024838816368038131012283552573401712157631493496992152428129403854693843994530960739500552945811824772267194197679811710252214618037160854268376876335431929 : Int) * 14739577086056419925845405896433186070681048250429652452805396290615581361577911024816367829700234109429158939424525981090164619585650619750285312 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082E2LogY) * q11EdgeS005G023082E2LogP6) / ((1 : Rat) - (q11EdgeS005G023082E2LogY ^ 2))))) + ((q11EdgeS005G023082E2LogK : Rat) * L2.lo)) = N3.frac (9312024838816368038131012283552573401712157631493496992152428129403854693843994530960739500552945811824772267194197679811710252214618037160854268376876335431929) (7028378050831041300699904392448990855541729092802835680391977448756972008503871452720817484712712340082721204483283033890802678864312467456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2105653869436631417977915128061883724383006892918521778972199470087940194511130146402338261385747729918451277060646568727166374226521517107183616 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (14739577086056419925845405896433186070681048250429652452805396290615581361577911024816367829700234109429158939424525981090164619585650619750285312 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1120325729954939696310962704350206511612938818270245924985695600966949171291506790870316681710077042095688578299796320415640 : Int) * 2105653869436631417977915128061883724383006892918521778972199470087940194511130146402338261385747729918451277060646568727166374226521517107183616 + (89882581955990835754797170643607910042412388519837376115077128754425513865981360666714588195453129532967476554915518798828125 : Int) * 18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711) * (14739577086056419925845405896433186070681048250429652452805396290615581361577911024816367829700234109429158939424525981090164619585650619750285312 : Int) = (-904661084918539824085390189668931851473556620275401816413541151287806656433269650949579887098117872102481514363907826341004933782100519817478005 : Int) * 18253385420740393216747771457314800331491528214442323260140047845078787267745582771303563995021089531787034013703394505353711 * 2105653869436631417977915128061883724383006892918521778972199470087940194511130146402338261385747729918451277060646568727166374226521517107183616 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082E2LogY) * q11EdgeS005G023082E2LogP6) / ((1 : Rat) - (q11EdgeS005G023082E2LogY ^ 2))))) = N3.frac (-904661084918539824085390189668931851473556620275401816413541151287806656433269650949579887098117872102481514363907826341004933782100519817478005) (14739577086056419925845405896433186070681048250429652452805396290615581361577911024816367829700234109429158939424525981090164619585650619750285312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14739577086056419925845405896433186070681048250429652452805396290615581361577911024816367829700234109429158939424525981090164619585650619750285312 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1034056876336 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1339961553277856356895036899675744188243731659129968404800490571874143760143446456801487984518203100857196267220411452826378601780513692704571392 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-904661084918539824085390189668931851473556620275401816413541151287806656433269650949579887098117872102481514363907826341004933782100519817478005 : Int) * 1034056876336 + (1 : Int) * 14739577086056419925845405896433186070681048250429652452805396290615581361577911024816367829700234109429158939424525981090164619585650619750285312) * (1339961553277856356895036899675744188243731659129968404800490571874143760143446456801487984518203100857196267220411452826378601780513692704571392 : Int) = (-82241916809480518000765005854661376284537389820069155664336946757064049661297428336601337279147742841599828803837682336360850257138389641965183 : Int) * 14739577086056419925845405896433186070681048250429652452805396290615581361577911024816367829700234109429158939424525981090164619585650619750285312 * 1034056876336 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082E2LogY) * q11EdgeS005G023082E2LogP6) / ((1 : Rat) - (q11EdgeS005G023082E2LogY ^ 2))))) + ((q11EdgeS005G023082E2LogUp - q11EdgeS005G023082E2LogDown) / q11EdgeS005G023082E2LogDown)) = N3.frac (-82241916809480518000765005854661376284537389820069155664336946757064049661297428336601337279147742841599828803837682336360850257138389641965183) (1339961553277856356895036899675744188243731659129968404800490571874143760143446456801487984518203100857196267220411452826378601780513692704571392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G023082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1339961553277856356895036899675744188243731659129968404800490571874143760143446456801487984518203100857196267220411452826378601780513692704571392 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (638943459166458300063627672040817350503793553891166880035634313523361091682170132065528862246610212734792836771207548535527516260392042496000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-82241916809480518000765005854661376284537389820069155664336946757064049661297428336601337279147742841599828803837682336360850257138389641965183 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1339961553277856356895036899675744188243731659129968404800490571874143760143446456801487984518203100857196267220411452826378601780513692704571392) * (638943459166458300063627672040817350503793553891166880035634313523361091682170132065528862246610212734792836771207548535527516260392042496000000000000000000000 : Int) = (846547712620287721428755807846263871076321659706283414187319462046806914571415699741343164397933222484088601962361927679838975969385458979589068754121358257781 : Int) * 1339961553277856356895036899675744188243731659129968404800490571874143760143446456801487984518203100857196267220411452826378601780513692704571392 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082E2LogY) * q11EdgeS005G023082E2LogP6) / ((1 : Rat) - (q11EdgeS005G023082E2LogY ^ 2))))) + ((q11EdgeS005G023082E2LogUp - q11EdgeS005G023082E2LogDown) / q11EdgeS005G023082E2LogDown)) + ((q11EdgeS005G023082E2LogK : Rat) * L2.hi)) = N3.frac (846547712620287721428755807846263871076321659706283414187319462046806914571415699741343164397933222484088601962361927679838975969385458979589068754121358257781) (638943459166458300063627672040817350503793553891166880035634313523361091682170132065528862246610212734792836771207548535527516260392042496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7028378050831041300699904392448990855541729092802835680391977448756972008503871452720817484712712340082721204483283033890802678864312467456000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1456762785719 : Int) * 7028378050831041300699904392448990855541729092802835680391977448756972008503871452720817484712712340082721204483283033890802678864312467456000000000000000000000 ≤ (9312024838816368038131012283552573401712157631493496992152428129403854693843994530960739500552945811824772267194197679811710252214618037160854268376876335431929 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (9312024838816368038131012283552573401712157631493496992152428129403854693843994530960739500552945811824772267194197679811710252214618037160854268376876335431929 : Int) * 1099511627776 < ((1456762785719 : Int)+1) * 7028378050831041300699904392448990855541729092802835680391977448756972008503871452720817484712712340082721204483283033890802678864312467456000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082E2LogY) * q11EdgeS005G023082E2LogP6) / ((1 : Rat) - (q11EdgeS005G023082E2LogY ^ 2))))) + ((q11EdgeS005G023082E2LogK : Rat) * L2.lo))) = N3.frac (1456762785719) 1099511627776 := root129_rdn_cert (1456762785719 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (638943459166458300063627672040817350503793553891166880035634313523361091682170132065528862246610212734792836771207548535527516260392042496000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1456762785721 : Int)-1) * 638943459166458300063627672040817350503793553891166880035634313523361091682170132065528862246610212734792836771207548535527516260392042496000000000000000000000 < (846547712620287721428755807846263871076321659706283414187319462046806914571415699741343164397933222484088601962361927679838975969385458979589068754121358257781 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (846547712620287721428755807846263871076321659706283414187319462046806914571415699741343164397933222484088601962361927679838975969385458979589068754121358257781 : Int) * 1099511627776 ≤ (1456762785721 : Int) * 638943459166458300063627672040817350503793553891166880035634313523361091682170132065528862246610212734792836771207548535527516260392042496000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082E2LogY) * q11EdgeS005G023082E2LogP6) / ((1 : Rat) - (q11EdgeS005G023082E2LogY ^ 2))))) + ((q11EdgeS005G023082E2LogUp - q11EdgeS005G023082E2LogDown) / q11EdgeS005G023082E2LogDown)) + ((q11EdgeS005G023082E2LogK : Rat) * L2.hi))) = N3.frac (1456762785721) 1099511627776 := root129_rup_cert (1456762785721 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G023082E2LogPositive.lo = N3.frac (1456762785719) (1099511627776) := by simp only [q11EdgeS005G023082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G023082E2LogPositive.hi = N3.frac (1456762785721) (1099511627776) := by simp only [q11EdgeS005G023082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1456762785719 : Int) * 1099511627776 = (1456762785719 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082E2LogY) * q11EdgeS005G023082E2LogP6) / ((1 : Rat) - (q11EdgeS005G023082E2LogY ^ 2))))) + ((q11EdgeS005G023082E2LogK : Rat) * L2.lo))) = q11EdgeS005G023082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1456762785721 : Int) * 1099511627776 = (1456762785721 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G023082E2LogY * q11EdgeS005G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082E2LogY) * q11EdgeS005G023082E2LogP6) / ((1 : Rat) - (q11EdgeS005G023082E2LogY ^ 2))))) + ((q11EdgeS005G023082E2LogUp - q11EdgeS005G023082E2LogDown) / q11EdgeS005G023082E2LogDown)) + ((q11EdgeS005G023082E2LogK : Rat) * L2.hi))) = q11EdgeS005G023082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G023082E2LogValue : QI := ⟨((1456762785719 : Rat) / 1099511627776), ((1456762785721 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G023082E2LogValue_exact : logI q11EdgeS005G023082E2LogArgument = q11EdgeS005G023082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082E2LogArgument q11EdgeS005G023082E2LogK q11EdgeS005G023082E2LogPositive q11EdgeS005G023082E2LogValue q11EdgeS005G023082E2LogK_exact q11EdgeS005G023082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082E2LogArgument = N3.frac (3902966371931615341480500068934639449128271281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1037505046134888753246295861253029182025000000 < (3902966371931615341480500068934639449128271281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082E2LogPositive.lo = N3.frac (1456762785719) (1099511627776) := by simp only [q11EdgeS005G023082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082E2LogPositive.hi = N3.frac (1456762785721) (1099511627776) := by simp only [q11EdgeS005G023082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082E2LogValue.lo = N3.frac (1456762785719) (1099511627776) := by simp only [q11EdgeS005G023082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082E2LogValue.hi = N3.frac (1456762785721) (1099511627776) := by simp only [q11EdgeS005G023082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1456762785719 : Int) * 1099511627776 = (1456762785719 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082E2LogPositive.lo = q11EdgeS005G023082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1456762785721 : Int) * 1099511627776 = (1456762785721 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082E2LogPositive.hi = q11EdgeS005G023082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082E2AtanMagnitude : Rat := ((56475641133062963897159 : Rat) / 26710827964350000000000)
def q11EdgeS005G023082E2AtanReduced : Rat := ((26710827964350000000000 : Rat) / 56475641133062963897159)
def q11EdgeS005G023082E2AtanRatio : Rat := ((-3053985204362963897159 : Rat) / 139662110230475927794318)
def q11EdgeS005G023082E2AtanDown : Rat := ((-24042972269 : Rat) / 1099511627776)
def q11EdgeS005G023082E2AtanUp : Rat := ((-6010743067 : Rat) / 274877906944)
def q11EdgeS005G023082E2AtanIndex : Nat := 2
theorem q11EdgeS005G023082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082E2AtanArgument = q11EdgeS005G023082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082E2AtanArgument = N3.frac (-56475641133062963897159) (26710827964350000000000) := by simp only [q11EdgeS005G023082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-56475641133062963897159 : Int) * 1 < (0 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G023082E2AtanArgument) = N3.frac (56475641133062963897159) (26710827964350000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-56475641133062963897159) (26710827964350000000000))
  have hBridge8 : q11EdgeS005G023082E2AtanMagnitude = N3.frac (56475641133062963897159) (26710827964350000000000) := by simp only [q11EdgeS005G023082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (56475641133062963897159 : Int) * 26710827964350000000000 = (56475641133062963897159 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G023082E2AtanArgument) = q11EdgeS005G023082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G023082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082E2AtanMagnitude = q11EdgeS005G023082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G023082E2AtanMagnitude = N3.frac (56475641133062963897159) (26710827964350000000000) := by simp only [q11EdgeS005G023082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 26710827964350000000000 < (56475641133062963897159 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G023082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (56475641133062963897159 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (56475641133062963897159 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 26710827964350000000000 * (56475641133062963897159 : Int) = (26710827964350000000000 : Int) * 1 * (56475641133062963897159 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G023082E2AtanMagnitude) = N3.frac (26710827964350000000000) (56475641133062963897159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G023082E2AtanReduced = N3.frac (26710827964350000000000) (56475641133062963897159) := by simp only [q11EdgeS005G023082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (56475641133062963897159 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (56475641133062963897159 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (26710827964350000000000 : Int) * 56475641133062963897159 = (26710827964350000000000 : Int) * 56475641133062963897159 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G023082E2AtanMagnitude) = q11EdgeS005G023082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G023082E2AtanIndex_exact : atIdx q11EdgeS005G023082E2AtanReduced = q11EdgeS005G023082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G023082E2AtanReduced = N3.frac (26710827964350000000000) (56475641133062963897159) := by simp only [q11EdgeS005G023082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (56475641133062963897159 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 56475641133062963897159 ≤ (26710827964350000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (56475641133062963897159 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 56475641133062963897159 ≤ (26710827964350000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (56475641133062963897159 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (26710827964350000000000 : Int) * 8 < (5 : Int) * 56475641133062963897159 := by decide +kernel
  have hBridge37 : q11EdgeS005G023082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G023082E2AtanIndex]
theorem q11EdgeS005G023082E2AtanRatio_exact : (q11EdgeS005G023082E2AtanReduced - (q11EdgeS005G023082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082E2AtanReduced * ((q11EdgeS005G023082E2AtanIndex : Rat) / 4)) = q11EdgeS005G023082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G023082E2AtanReduced = N3.frac (26710827964350000000000) (56475641133062963897159) := by simp only [q11EdgeS005G023082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G023082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G023082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G023082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (56475641133062963897159 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (112951282266125927794318 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((26710827964350000000000 : Int) * 2 - (1 : Int) * 56475641133062963897159) * (112951282266125927794318 : Int) = (-3053985204362963897159 : Int) * 56475641133062963897159 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082E2AtanReduced - ((q11EdgeS005G023082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3053985204362963897159) (112951282266125927794318) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (56475641133062963897159 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56475641133062963897159 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26710827964350000000000 : Int) * (1 : Int) * (56475641133062963897159 : Int) = (13355413982175000000000 : Int) * 56475641133062963897159 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082E2AtanReduced * ((q11EdgeS005G023082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (13355413982175000000000) (56475641133062963897159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (56475641133062963897159 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56475641133062963897159 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 56475641133062963897159 + (13355413982175000000000 : Int) * 1) * (56475641133062963897159 : Int) = (69831055115237963897159 : Int) * 1 * 56475641133062963897159 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082E2AtanReduced * ((q11EdgeS005G023082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (69831055115237963897159) (56475641133062963897159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (112951282266125927794318 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (56475641133062963897159 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (139662110230475927794318 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69831055115237963897159 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-3053985204362963897159 : Int) * 56475641133062963897159 * (139662110230475927794318 : Int) = (-3053985204362963897159 : Int) * 112951282266125927794318 * (69831055115237963897159 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082E2AtanReduced - ((q11EdgeS005G023082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082E2AtanReduced * ((q11EdgeS005G023082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3053985204362963897159) (139662110230475927794318) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082E2AtanRatio = N3.frac (-3053985204362963897159) (139662110230475927794318) := by simp only [q11EdgeS005G023082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (139662110230475927794318 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (139662110230475927794318 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-3053985204362963897159 : Int) * 139662110230475927794318 = (-3053985204362963897159 : Int) * 139662110230475927794318 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082E2AtanReduced - ((q11EdgeS005G023082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082E2AtanReduced * ((q11EdgeS005G023082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082E2AtanDown_exact : rdn q11EdgeS005G023082E2AtanRatio = q11EdgeS005G023082E2AtanDown := by
  have hBridge1 : q11EdgeS005G023082E2AtanRatio = N3.frac (-3053985204362963897159) (139662110230475927794318) := by simp only [q11EdgeS005G023082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (139662110230475927794318 : Nat) := by decide +kernel
  have hInt3 : (-24042972269 : Int) * 139662110230475927794318 ≤ (-3053985204362963897159 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3053985204362963897159 : Int) * 1099511627776 < ((-24042972269 : Int)+1) * 139662110230475927794318 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082E2AtanRatio) = N3.frac (-24042972269) 1099511627776 := root129_rdn_cert (-24042972269 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-24042972269 : Int) * 1099511627776 = (-24042972269 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082E2AtanRatio) = q11EdgeS005G023082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082E2AtanUp_exact : rup q11EdgeS005G023082E2AtanRatio = q11EdgeS005G023082E2AtanUp := by
  have hBridge1 : q11EdgeS005G023082E2AtanRatio = N3.frac (-3053985204362963897159) (139662110230475927794318) := by simp only [q11EdgeS005G023082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (139662110230475927794318 : Nat) := by decide +kernel
  have hInt3 : ((-24042972268 : Int)-1) * 139662110230475927794318 < (-3053985204362963897159 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3053985204362963897159 : Int) * 1099511627776 ≤ (-24042972268 : Int) * 139662110230475927794318 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082E2AtanRatio) = N3.frac (-24042972268) 1099511627776 := root129_rup_cert (-24042972268 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082E2AtanUp = N3.frac (-6010743067) (274877906944) := by simp only [q11EdgeS005G023082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-24042972268 : Int) * 274877906944 = (-6010743067 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082E2AtanRatio) = q11EdgeS005G023082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082E2AtanH0 : Rat := ((8946070113834262795006060943562868704440406463383598114705861865679797340540362557159122521814270115004285769350878126082413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G023082E2AtanH1 : Rat := ((2466357471489960982652269765797326566386409605949995115348351294009146877668674056608065998851562907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G023082E2AtanH2 : Rat := ((1224006974453371437116364725022858575829463940139297229791487195012525556893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G023082E2AtanH3 : Rat := ((144634872689646885807051774974378876031545815862575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G023082E2AtanH4 : Rat := ((13292981435121169794692687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G023082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082E2AtanP1 : Rat := ((578064515527903008361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G023082E2AtanP2 : Rat := ((334158584112509218269166406066594035906321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G023082E2AtanP3 : Rat := ((193165220034487668514440693593816066278353546759162309075749881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G023082E2AtanP4 : Rat := ((111661959336076898140201478418703073271899219980302784550269518122944370611887755041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G023082E2AtanP5 : Rat := ((64547816426505698379118614392236285391823055275023848255812201240776059020201291457279734350402542897801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G023082E2AtanP6 : Rat := ((37312802230972036152947418789566086121741226114062000965313155761594034519579253207696004688669627492080442138608502471514161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G023082E2AtanH6_exact : hsum (-q11EdgeS005G023082E2AtanDown ^ 2) 6 0 = q11EdgeS005G023082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge8 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (-578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082E2AtanH5_exact : hsum (-q11EdgeS005G023082E2AtanDown ^ 2) 5 1 = q11EdgeS005G023082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge8 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (-578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-578064515527903008361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH6)) = q11EdgeS005G023082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082E2AtanDown ^ 2) 5 0 q11EdgeS005G023082E2AtanH6 q11EdgeS005G023082E2AtanH5 q11EdgeS005G023082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_27b9fb088eb5d3a3 : q11EdgeS005G023082E2AtanH4 = N3.frac (13292981435121169794692687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanH4_exact : hsum (-q11EdgeS005G023082E2AtanDown ^ 2) 4 2 = q11EdgeS005G023082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge8 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (-578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E2AtanH4 = N3.frac (13292981435121169794692687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_27b9fb088eb5d3a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-578064515527903008361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-578064515527903008361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH5) = N3.frac (-578064515527903008361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-578064515527903008361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292981435121169794692687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH5)) = N3.frac (13292981435121169794692687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292981435121169794692687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292981435121169794692687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH5)) = q11EdgeS005G023082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082E2AtanDown ^ 2) 4 1 q11EdgeS005G023082E2AtanH5 q11EdgeS005G023082E2AtanH4 q11EdgeS005G023082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_964fe12dbca3fdb8 : q11EdgeS005G023082E2AtanH3 = N3.frac (144634872689646885807051774974378876031545815862575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanH3_exact : hsum (-q11EdgeS005G023082E2AtanDown ^ 2) 3 3 = q11EdgeS005G023082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge8 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (-578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E2AtanH3 = N3.frac (144634872689646885807051774974378876031545815862575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_964fe12dbca3fdb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082E2AtanH4 = N3.frac (13292981435121169794692687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_27b9fb088eb5d3a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-578064515527903008361 : Int) * (13292981435121169794692687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7684200873214727873289066361877559198786556007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH4) = N3.frac (-7684200873214727873289066361877559198786556007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7684200873214727873289066361877559198786556007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144634872689646885807051774974378876031545815862575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH4)) = N3.frac (144634872689646885807051774974378876031545815862575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144634872689646885807051774974378876031545815862575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144634872689646885807051774974378876031545815862575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH4)) = q11EdgeS005G023082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082E2AtanDown ^ 2) 3 2 q11EdgeS005G023082E2AtanH4 q11EdgeS005G023082E2AtanH3 q11EdgeS005G023082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ee2a28ec8a0868f5 : q11EdgeS005G023082E2AtanH2 = N3.frac (1224006974453371437116364725022858575829463940139297229791487195012525556893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanH2_exact : hsum (-q11EdgeS005G023082E2AtanDown ^ 2) 2 4 = q11EdgeS005G023082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge8 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (-578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E2AtanH2 = N3.frac (1224006974453371437116364725022858575829463940139297229791487195012525556893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ee2a28ec8a0868f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082E2AtanH3 = N3.frac (144634872689646885807051774974378876031545815862575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_964fe12dbca3fdb8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-578064515527903008361 : Int) * (144634872689646885807051774974378876031545815862575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-83608287609780656972088598396791127796480079101341637357180496651989575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH3) = N3.frac (-83608287609780656972088598396791127796480079101341637357180496651989575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-83608287609780656972088598396791127796480079101341637357180496651989575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224006974453371437116364725022858575829463940139297229791487195012525556893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH3)) = N3.frac (1224006974453371437116364725022858575829463940139297229791487195012525556893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224006974453371437116364725022858575829463940139297229791487195012525556893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224006974453371437116364725022858575829463940139297229791487195012525556893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH3)) = q11EdgeS005G023082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082E2AtanDown ^ 2) 2 3 q11EdgeS005G023082E2AtanH3 q11EdgeS005G023082E2AtanH2 q11EdgeS005G023082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c9ddc854682979cb : q11EdgeS005G023082E2AtanH1 = N3.frac (2466357471489960982652269765797326566386409605949995115348351294009146877668674056608065998851562907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanH1_exact : hsum (-q11EdgeS005G023082E2AtanDown ^ 2) 1 5 = q11EdgeS005G023082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge8 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (-578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E2AtanH1 = N3.frac (2466357471489960982652269765797326566386409605949995115348351294009146877668674056608065998851562907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c9ddc854682979cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082E2AtanH2 = N3.frac (1224006974453371437116364725022858575829463940139297229791487195012525556893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ee2a28ec8a0868f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-578064515527903008361 : Int) * (1224006974453371437116364725022858575829463940139297229791487195012525556893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-707554998690162513980304828506125979714117371938833940481763025516905607965778668455211560182373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH2) = N3.frac (-707554998690162513980304828506125979714117371938833940481763025516905607965778668455211560182373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-707554998690162513980304828506125979714117371938833940481763025516905607965778668455211560182373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466357471489960982652269765797326566386409605949995115348351294009146877668674056608065998851562907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH2)) = N3.frac (2466357471489960982652269765797326566386409605949995115348351294009146877668674056608065998851562907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466357471489960982652269765797326566386409605949995115348351294009146877668674056608065998851562907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466357471489960982652269765797326566386409605949995115348351294009146877668674056608065998851562907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH2)) = q11EdgeS005G023082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082E2AtanDown ^ 2) 1 4 q11EdgeS005G023082E2AtanH2 q11EdgeS005G023082E2AtanH1 q11EdgeS005G023082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a8459e4173c2db46 : q11EdgeS005G023082E2AtanH0 = N3.frac (8946070113834262795006060943562868704440406463383598114705861865679797340540362557159122521814270115004285769350878126082413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanH0_exact : hsum (-q11EdgeS005G023082E2AtanDown ^ 2) 0 6 = q11EdgeS005G023082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge8 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (-578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082E2AtanH0 = N3.frac (8946070113834262795006060943562868704440406463383598114705861865679797340540362557159122521814270115004285769350878126082413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8459e4173c2db46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082E2AtanH1 = N3.frac (2466357471489960982652269765797326566386409605949995115348351294009146877668674056608065998851562907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c9ddc854682979cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-578064515527903008361 : Int) * (2466357471489960982652269765797326566386409605949995115348351294009146877668674056608065998851562907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1425713736875468151698987427567440112024108769661357252372804733546669747992182232598627301407470921118721534691938465427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH1) = N3.frac (-1425713736875468151698987427567440112024108769661357252372804733546669747992182232598627301407470921118721534691938465427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1425713736875468151698987427567440112024108769661357252372804733546669747992182232598627301407470921118721534691938465427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946070113834262795006060943562868704440406463383598114705861865679797340540362557159122521814270115004285769350878126082413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH1)) = N3.frac (8946070113834262795006060943562868704440406463383598114705861865679797340540362557159122521814270115004285769350878126082413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946070113834262795006060943562868704440406463383598114705861865679797340540362557159122521814270115004285769350878126082413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946070113834262795006060943562868704440406463383598114705861865679797340540362557159122521814270115004285769350878126082413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082E2AtanDown ^ 2)) * q11EdgeS005G023082E2AtanH1)) = q11EdgeS005G023082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082E2AtanDown ^ 2) 0 5 q11EdgeS005G023082E2AtanH1 q11EdgeS005G023082E2AtanH0 q11EdgeS005G023082E2AtanH1_exact hBridge33
theorem q11EdgeS005G023082E2AtanP0_exact : (q11EdgeS005G023082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G023082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7b839e4f7b6f4029 : q11EdgeS005G023082E2AtanP1 = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanP1_exact : (q11EdgeS005G023082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G023082E2AtanP1 = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b839e4f7b6f4029
  have hBridge2 : q11EdgeS005G023082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge10 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (578064515527903008361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082E2AtanP0 * (q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (578064515527903008361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (578064515527903008361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082E2AtanP0 * (q11EdgeS005G023082E2AtanDown ^ 2)) = q11EdgeS005G023082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E2AtanDown ^ 2) 0 q11EdgeS005G023082E2AtanP0 q11EdgeS005G023082E2AtanP1 q11EdgeS005G023082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7d335f7d005cbbc0 : q11EdgeS005G023082E2AtanP2 = N3.frac (334158584112509218269166406066594035906321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanP2_exact : (q11EdgeS005G023082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G023082E2AtanP2 = N3.frac (334158584112509218269166406066594035906321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d335f7d005cbbc0
  have hBridge2 : q11EdgeS005G023082E2AtanP1 = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b839e4f7b6f4029
  have hBridge3 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge10 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (578064515527903008361 : Int) * (578064515527903008361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (334158584112509218269166406066594035906321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082E2AtanP1 * (q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (334158584112509218269166406066594035906321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (334158584112509218269166406066594035906321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (334158584112509218269166406066594035906321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082E2AtanP1 * (q11EdgeS005G023082E2AtanDown ^ 2)) = q11EdgeS005G023082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E2AtanDown ^ 2) 1 q11EdgeS005G023082E2AtanP1 q11EdgeS005G023082E2AtanP2 q11EdgeS005G023082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_024e6022198be334 : q11EdgeS005G023082E2AtanP3 = N3.frac (193165220034487668514440693593816066278353546759162309075749881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanP3_exact : (q11EdgeS005G023082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G023082E2AtanP3 = N3.frac (193165220034487668514440693593816066278353546759162309075749881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_024e6022198be334
  have hBridge2 : q11EdgeS005G023082E2AtanP2 = N3.frac (334158584112509218269166406066594035906321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d335f7d005cbbc0
  have hBridge3 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge10 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (334158584112509218269166406066594035906321 : Int) * (578064515527903008361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (193165220034487668514440693593816066278353546759162309075749881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082E2AtanP2 * (q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (193165220034487668514440693593816066278353546759162309075749881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193165220034487668514440693593816066278353546759162309075749881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (193165220034487668514440693593816066278353546759162309075749881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082E2AtanP2 * (q11EdgeS005G023082E2AtanDown ^ 2)) = q11EdgeS005G023082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E2AtanDown ^ 2) 2 q11EdgeS005G023082E2AtanP2 q11EdgeS005G023082E2AtanP3 q11EdgeS005G023082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bdf06c483b801b66 : q11EdgeS005G023082E2AtanP4 = N3.frac (111661959336076898140201478418703073271899219980302784550269518122944370611887755041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanP4_exact : (q11EdgeS005G023082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G023082E2AtanP4 = N3.frac (111661959336076898140201478418703073271899219980302784550269518122944370611887755041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdf06c483b801b66
  have hBridge2 : q11EdgeS005G023082E2AtanP3 = N3.frac (193165220034487668514440693593816066278353546759162309075749881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_024e6022198be334
  have hBridge3 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge10 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193165220034487668514440693593816066278353546759162309075749881 : Int) * (578064515527903008361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (111661959336076898140201478418703073271899219980302784550269518122944370611887755041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082E2AtanP3 * (q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (111661959336076898140201478418703073271899219980302784550269518122944370611887755041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111661959336076898140201478418703073271899219980302784550269518122944370611887755041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (111661959336076898140201478418703073271899219980302784550269518122944370611887755041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082E2AtanP3 * (q11EdgeS005G023082E2AtanDown ^ 2)) = q11EdgeS005G023082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E2AtanDown ^ 2) 3 q11EdgeS005G023082E2AtanP3 q11EdgeS005G023082E2AtanP4 q11EdgeS005G023082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec1c2ff15bf3d937 : q11EdgeS005G023082E2AtanP5 = N3.frac (64547816426505698379118614392236285391823055275023848255812201240776059020201291457279734350402542897801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanP5_exact : (q11EdgeS005G023082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G023082E2AtanP5 = N3.frac (64547816426505698379118614392236285391823055275023848255812201240776059020201291457279734350402542897801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ec1c2ff15bf3d937
  have hBridge2 : q11EdgeS005G023082E2AtanP4 = N3.frac (111661959336076898140201478418703073271899219980302784550269518122944370611887755041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdf06c483b801b66
  have hBridge3 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge10 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111661959336076898140201478418703073271899219980302784550269518122944370611887755041 : Int) * (578064515527903008361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (64547816426505698379118614392236285391823055275023848255812201240776059020201291457279734350402542897801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082E2AtanP4 * (q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (64547816426505698379118614392236285391823055275023848255812201240776059020201291457279734350402542897801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64547816426505698379118614392236285391823055275023848255812201240776059020201291457279734350402542897801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (64547816426505698379118614392236285391823055275023848255812201240776059020201291457279734350402542897801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082E2AtanP4 * (q11EdgeS005G023082E2AtanDown ^ 2)) = q11EdgeS005G023082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E2AtanDown ^ 2) 4 q11EdgeS005G023082E2AtanP4 q11EdgeS005G023082E2AtanP5 q11EdgeS005G023082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_58bd3457ff96c170 : q11EdgeS005G023082E2AtanP6 = N3.frac (37312802230972036152947418789566086121741226114062000965313155761594034519579253207696004688669627492080442138608502471514161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanP6_exact : (q11EdgeS005G023082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G023082E2AtanP6 = N3.frac (37312802230972036152947418789566086121741226114062000965313155761594034519579253207696004688669627492080442138608502471514161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_58bd3457ff96c170
  have hBridge2 : q11EdgeS005G023082E2AtanP5 = N3.frac (64547816426505698379118614392236285391823055275023848255812201240776059020201291457279734350402542897801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ec1c2ff15bf3d937
  have hBridge3 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24042972269 : Int) * (-24042972269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (578064515527903008361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082E2AtanDown ^ 2) = (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanDown) := pow_two q11EdgeS005G023082E2AtanDown
  have hBridge10 : (q11EdgeS005G023082E2AtanDown ^ 2) = N3.frac (578064515527903008361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64547816426505698379118614392236285391823055275023848255812201240776059020201291457279734350402542897801 : Int) * (578064515527903008361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (37312802230972036152947418789566086121741226114062000965313155761594034519579253207696004688669627492080442138608502471514161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082E2AtanP5 * (q11EdgeS005G023082E2AtanDown ^ 2)) = N3.frac (37312802230972036152947418789566086121741226114062000965313155761594034519579253207696004688669627492080442138608502471514161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37312802230972036152947418789566086121741226114062000965313155761594034519579253207696004688669627492080442138608502471514161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (37312802230972036152947418789566086121741226114062000965313155761594034519579253207696004688669627492080442138608502471514161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082E2AtanP5 * (q11EdgeS005G023082E2AtanDown ^ 2)) = q11EdgeS005G023082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082E2AtanDown ^ 2) 5 q11EdgeS005G023082E2AtanP5 q11EdgeS005G023082E2AtanP6 q11EdgeS005G023082E2AtanP5_exact hBridge19
def q11EdgeS005G023082E2AtanSeries : QI := ⟨((-3380363926802692390346731867113156167628166296331346724680851175764994386043093398571550769660394331403177115831625175615442132467109773636258983595262646263621 : Rat) / (45045 * 2 ^ 520)), ((-3380363926662073226891531020112198782365024443077172539345194072176384313148089697832717628478047939024308995127616151125276446032715464247135728541569662214331 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G023082E2AtanShifted : QI := ⟨((6514101802114591320884439690753310518122125623553565091178915047260558315679982130843761716436037701982191690277732160045077610105826829683686911239172537569029365625032725963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1302820360425600361871472083740514418431722291802110968676601947900752251304676436086933563103995643515578933877133167442682549353618310444608329800103806108462983311625095281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G023082E2AtanPositive : QI := ⟨((3329454235266499024123121641832565272954164270984274342900954517433771179532263894434787626435981826781756431322437451439363293738328108636812424595619182720234000634804107151 : Rat) / (859165191650390625 * 2 ^ 520)), ((16647271176345905609162253877078428794074679255325161068614666599894063765225856951602789404693373932166843586374531110744582450697168237422721956399997110339499145869745007157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G023082E2AtanValue : QI := ⟨((-1241362030101 : Rat) / 1099511627776), ((-1241362030099 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6adb17ba9fb768f4 : q11EdgeS005G023082E2AtanSeries.lo = N3.frac (-3380363926802692390346731867113156167628166296331346724680851175764994386043093398571550769660394331403177115831625175615442132467109773636258983595262646263621) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d39da58b690b9dc0 : q11EdgeS005G023082E2AtanSeries.hi = N3.frac (-3380363926662073226891531020112198782365024443077172539345194072176384313148089697832717628478047939024308995127616151125276446032715464247135728541569662214331) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanSeries_exact : atser q11EdgeS005G023082E2AtanRatio = q11EdgeS005G023082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082E2AtanRatio q11EdgeS005G023082E2AtanDown q11EdgeS005G023082E2AtanUp q11EdgeS005G023082E2AtanH0 q11EdgeS005G023082E2AtanP6 q11EdgeS005G023082E2AtanSeries
    q11EdgeS005G023082E2AtanDown_exact q11EdgeS005G023082E2AtanUp_exact q11EdgeS005G023082E2AtanH0_exact q11EdgeS005G023082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082E2AtanDown = N3.frac (-24042972269) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082E2AtanUp = N3.frac (-6010743067) (274877906944) := by simp only [q11EdgeS005G023082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082E2AtanH0 = N3.frac (8946070113834262795006060943562868704440406463383598114705861865679797340540362557159122521814270115004285769350878126082413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8459e4173c2db46
  have hBridge7 : q11EdgeS005G023082E2AtanP6 = N3.frac (37312802230972036152947418789566086121741226114062000965313155761594034519579253207696004688669627492080442138608502471514161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_58bd3457ff96c170
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-24042972269 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-24042972269 : Int) * (8946070113834262795006060943562868704440406463383598114705861865679797340540362557159122521814270115004285769350878126082413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-215090115663446853642389154953006026318948649762220213381313717928283970292151886436982710212353843943523483568654492916198141367605097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanH0) = N3.frac (-215090115663446853642389154953006026318948649762220213381313717928283970292151886436982710212353843943523483568654492916198141367605097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G023082E2AtanDown) = N3.frac (24042972269) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-24042972269) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (24042972269 : Int) * (37312802230972036152947418789566086121741226114062000965313155761594034519579253207696004688669627492080442138608502471514161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (897110669317941998139780232572666955167890057454451320155675434876882947190072722420364338111777832294650087455823279170232935363801309 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G023082E2AtanDown) * q11EdgeS005G023082E2AtanP6) = N3.frac (897110669317941998139780232572666955167890057454451320155675434876882947190072722420364338111777832294650087455823279170232935363801309) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (897110669317941998139780232572666955167890057454451320155675434876882947190072722420364338111777832294650087455823279170232935363801309 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (897110669317941998139780232572666955167890057454451320155675434876882947190072722420364338111777832294650087455823279170232935363801309 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G023082E2AtanDown) * q11EdgeS005G023082E2AtanP6) / (13 : Rat)) = N3.frac (897110669317941998139780232572666955167890057454451320155675434876882947190072722420364338111777832294650087455823279170232935363801309) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-215090115663446853642389154953006026318948649762220213381313717928283970292151886436982710212353843943523483568654492916198141367605097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (897110669317941998139780232572666955167890057454451320155675434876882947190072722420364338111777832294650087455823279170232935363801309 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3380363926802692390346731867113156167628166296331346724680851175764994386043093398571550769660394331403177115831625175615442132467109773636258983595262646263621 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanH0) - (((-q11EdgeS005G023082E2AtanDown) * q11EdgeS005G023082E2AtanP6) / (13 : Rat))) = N3.frac (-3380363926802692390346731867113156167628166296331346724680851175764994386043093398571550769660394331403177115831625175615442132467109773636258983595262646263621) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-215090115663446853642389154953006026318948649762220213381313717928283970292151886436982710212353843943523483568654492916198141367605097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (897110669317941998139780232572666955167890057454451320155675434876882947190072722420364338111777832294650087455823279170232935363801309 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3380363926802692390340514890174782829581057619319618142681537697666835038394414567807853970836367127436803990968510555237640207361040918311609269353191503192251 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanH0) + (((-q11EdgeS005G023082E2AtanDown) * q11EdgeS005G023082E2AtanP6) / (13 : Rat))) = N3.frac (-3380363926802692390340514890174782829581057619319618142681537697666835038394414567807853970836367127436803990968510555237640207361040918311609269353191503192251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-6010743067 : Int) * 1099511627776 - (-24042972269 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G023082E2AtanUp - q11EdgeS005G023082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3380363926802692390340514890174782829581057619319618142681537697666835038394414567807853970836367127436803990968510555237640207361040918311609269353191503192251 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3380363926662073226891531020112198782365024443077172539345194072176384313148089697832717628478047939024308995127616151125276446032715464247135728541569662214331 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanH0) + (((-q11EdgeS005G023082E2AtanDown) * q11EdgeS005G023082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G023082E2AtanUp - q11EdgeS005G023082E2AtanDown)) = N3.frac (-3380363926662073226891531020112198782365024443077172539345194072176384313148089697832717628478047939024308995127616151125276446032715464247135728541569662214331) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G023082E2AtanSeries.lo = N3.frac (-3380363926802692390346731867113156167628166296331346724680851175764994386043093398571550769660394331403177115831625175615442132467109773636258983595262646263621) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6adb17ba9fb768f4
  have hBridge53 : q11EdgeS005G023082E2AtanSeries.hi = N3.frac (-3380363926662073226891531020112198782365024443077172539345194072176384313148089697832717628478047939024308995127616151125276446032715464247135728541569662214331) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d39da58b690b9dc0
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3380363926802692390346731867113156167628166296331346724680851175764994386043093398571550769660394331403177115831625175615442132467109773636258983595262646263621 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3380363926802692390346731867113156167628166296331346724680851175764994386043093398571550769660394331403177115831625175615442132467109773636258983595262646263621 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanH0) - (((-q11EdgeS005G023082E2AtanDown) * q11EdgeS005G023082E2AtanP6) / (13 : Rat))) = q11EdgeS005G023082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3380363926662073226891531020112198782365024443077172539345194072176384313148089697832717628478047939024308995127616151125276446032715464247135728541569662214331 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3380363926662073226891531020112198782365024443077172539345194072176384313148089697832717628478047939024308995127616151125276446032715464247135728541569662214331 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G023082E2AtanDown * q11EdgeS005G023082E2AtanH0) + (((-q11EdgeS005G023082E2AtanDown) * q11EdgeS005G023082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G023082E2AtanUp - q11EdgeS005G023082E2AtanDown)) = q11EdgeS005G023082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7098c49b356bfc6a : q11EdgeS005G023082E2AtanShifted.lo = N3.frac (6514101802114591320884439690753310518122125623553565091178915047260558315679982130843761716436037701982191690277732160045077610105826829683686911239172537569029365625032725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29779a31e18ebea7 : q11EdgeS005G023082E2AtanShifted.hi = N3.frac (1302820360425600361871472083740514418431722291802110968676601947900752251304676436086933563103995643515578933877133167442682549353618310444608329800103806108462983311625095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanShifted_exact : atanS q11EdgeS005G023082E2AtanReduced = q11EdgeS005G023082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082E2AtanReduced q11EdgeS005G023082E2AtanRatio q11EdgeS005G023082E2AtanIndex q11EdgeS005G023082E2AtanSeries q11EdgeS005G023082E2AtanShifted
    q11EdgeS005G023082E2AtanIndex_exact q11EdgeS005G023082E2AtanRatio_exact q11EdgeS005G023082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082E2AtanSeries.lo = N3.frac (-3380363926802692390346731867113156167628166296331346724680851175764994386043093398571550769660394331403177115831625175615442132467109773636258983595262646263621) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6adb17ba9fb768f4
  have hBridge9 : q11EdgeS005G023082E2AtanSeries.hi = N3.frac (-3380363926662073226891531020112198782365024443077172539345194072176384313148089697832717628478047939024308995127616151125276446032715464247135728541569662214331) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d39da58b690b9dc0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3380363926802692390346731867113156167628166296331346724680851175764994386043093398571550769660394331403177115831625175615442132467109773636258983595262646263621 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6514101802114591320884439690753310518122125623553565091178915047260558315679982130843761716436037701982191690277732160045077610105826829683686911239172537569029365625032725963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G023082E2AtanSeries.lo) = N3.frac (6514101802114591320884439690753310518122125623553565091178915047260558315679982130843761716436037701982191690277732160045077610105826829683686911239172537569029365625032725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3380363926662073226891531020112198782365024443077172539345194072176384313148089697832717628478047939024308995127616151125276446032715464247135728541569662214331 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1302820360425600361871472083740514418431722291802110968676601947900752251304676436086933563103995643515578933877133167442682549353618310444608329800103806108462983311625095281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G023082E2AtanSeries.hi) = N3.frac (1302820360425600361871472083740514418431722291802110968676601947900752251304676436086933563103995643515578933877133167442682549353618310444608329800103806108462983311625095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082E2AtanShifted.lo = N3.frac (6514101802114591320884439690753310518122125623553565091178915047260558315679982130843761716436037701982191690277732160045077610105826829683686911239172537569029365625032725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7098c49b356bfc6a
  have hBridge21 : q11EdgeS005G023082E2AtanShifted.hi = N3.frac (1302820360425600361871472083740514418431722291802110968676601947900752251304676436086933563103995643515578933877133167442682549353618310444608329800103806108462983311625095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29779a31e18ebea7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6514101802114591320884439690753310518122125623553565091178915047260558315679982130843761716436037701982191690277732160045077610105826829683686911239172537569029365625032725963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6514101802114591320884439690753310518122125623553565091178915047260558315679982130843761716436037701982191690277732160045077610105826829683686911239172537569029365625032725963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G023082E2AtanSeries.lo) = q11EdgeS005G023082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1302820360425600361871472083740514418431722291802110968676601947900752251304676436086933563103995643515578933877133167442682549353618310444608329800103806108462983311625095281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1302820360425600361871472083740514418431722291802110968676601947900752251304676436086933563103995643515578933877133167442682549353618310444608329800103806108462983311625095281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G023082E2AtanSeries.hi) = q11EdgeS005G023082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0c3ff90abb35b26d : q11EdgeS005G023082E2AtanPositive.lo = N3.frac (3329454235266499024123121641832565272954164270984274342900954517433771179532263894434787626435981826781756431322437451439363293738328108636812424595619182720234000634804107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62d27c8f35edac6f : q11EdgeS005G023082E2AtanPositive.hi = N3.frac (16647271176345905609162253877078428794074679255325161068614666599894063765225856951602789404693373932166843586374531110744582450697168237422721956399997110339499145869745007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082E2AtanPositive_exact : atanP q11EdgeS005G023082E2AtanMagnitude = q11EdgeS005G023082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082E2AtanMagnitude q11EdgeS005G023082E2AtanReduced q11EdgeS005G023082E2AtanShifted q11EdgeS005G023082E2AtanPositive
    q11EdgeS005G023082E2AtanReduced_exact q11EdgeS005G023082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082E2AtanMagnitude = N3.frac (56475641133062963897159) (26710827964350000000000) := by simp only [q11EdgeS005G023082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 26710827964350000000000 < (56475641133062963897159 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G023082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G023082E2AtanShifted.lo = N3.frac (6514101802114591320884439690753310518122125623553565091178915047260558315679982130843761716436037701982191690277732160045077610105826829683686911239172537569029365625032725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7098c49b356bfc6a
  have hBridge24 : q11EdgeS005G023082E2AtanShifted.hi = N3.frac (1302820360425600361871472083740514418431722291802110968676601947900752251304676436086933563103995643515578933877133167442682549353618310444608329800103806108462983311625095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29779a31e18ebea7
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1302820360425600361871472083740514418431722291802110968676601947900752251304676436086933563103995643515578933877133167442682549353618310444608329800103806108462983311625095281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3329454235266499024123121641832565272954164270984274342900954517433771179532263894434787626435981826781756431322437451439363293738328108636812424595619182720234000634804107151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082E2AtanShifted.hi) = N3.frac (3329454235266499024123121641832565272954164270984274342900954517433771179532263894434787626435981826781756431322437451439363293738328108636812424595619182720234000634804107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6514101802114591320884439690753310518122125623553565091178915047260558315679982130843761716436037701982191690277732160045077610105826829683686911239172537569029365625032725963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16647271176345905609162253877078428794074679255325161068614666599894063765225856951602789404693373932166843586374531110744582450697168237422721956399997110339499145869745007157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082E2AtanShifted.lo) = N3.frac (16647271176345905609162253877078428794074679255325161068614666599894063765225856951602789404693373932166843586374531110744582450697168237422721956399997110339499145869745007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G023082E2AtanPositive.lo = N3.frac (3329454235266499024123121641832565272954164270984274342900954517433771179532263894434787626435981826781756431322437451439363293738328108636812424595619182720234000634804107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c3ff90abb35b26d
  have hBridge46 : q11EdgeS005G023082E2AtanPositive.hi = N3.frac (16647271176345905609162253877078428794074679255325161068614666599894063765225856951602789404693373932166843586374531110744582450697168237422721956399997110339499145869745007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62d27c8f35edac6f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3329454235266499024123121641832565272954164270984274342900954517433771179532263894434787626435981826781756431322437451439363293738328108636812424595619182720234000634804107151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3329454235266499024123121641832565272954164270984274342900954517433771179532263894434787626435981826781756431322437451439363293738328108636812424595619182720234000634804107151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082E2AtanShifted.hi) = q11EdgeS005G023082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16647271176345905609162253877078428794074679255325161068614666599894063765225856951602789404693373932166843586374531110744582450697168237422721956399997110339499145869745007157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16647271176345905609162253877078428794074679255325161068614666599894063765225856951602789404693373932166843586374531110744582450697168237422721956399997110339499145869745007157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082E2AtanShifted.lo) = q11EdgeS005G023082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G023082E2AtanValue_exact : atanI q11EdgeS005G023082E2AtanArgument = q11EdgeS005G023082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082E2AtanArgument q11EdgeS005G023082E2AtanMagnitude q11EdgeS005G023082E2AtanPositive q11EdgeS005G023082E2AtanValue
    q11EdgeS005G023082E2AtanMagnitude_exact q11EdgeS005G023082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082E2AtanArgument = N3.frac (-56475641133062963897159) (26710827964350000000000) := by simp only [q11EdgeS005G023082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-56475641133062963897159 : Int) * 1 < (0 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082E2AtanPositive.lo = N3.frac (3329454235266499024123121641832565272954164270984274342900954517433771179532263894434787626435981826781756431322437451439363293738328108636812424595619182720234000634804107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c3ff90abb35b26d
  have hBridge10 : q11EdgeS005G023082E2AtanPositive.hi = N3.frac (16647271176345905609162253877078428794074679255325161068614666599894063765225856951602789404693373932166843586374531110744582450697168237422721956399997110339499145869745007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62d27c8f35edac6f
  have hBridge11 : (-q11EdgeS005G023082E2AtanPositive.hi) = N3.frac (-16647271176345905609162253877078428794074679255325161068614666599894063765225856951602789404693373932166843586374531110744582450697168237422721956399997110339499145869745007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (16647271176345905609162253877078428794074679255325161068614666599894063765225856951602789404693373932166843586374531110744582450697168237422721956399997110339499145869745007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1241362030101 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-16647271176345905609162253877078428794074679255325161068614666599894063765225856951602789404693373932166843586374531110744582450697168237422721956399997110339499145869745007157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5673916685482517847644618330775316001921771925084583732753026498736114142900457645792117506538448379650594466767482292551815945454380554222684513911537528194999910758160007168 rfl
  have hInt14 : (-16647271176345905609162253877078428794074679255325161068614666599894063765225856951602789404693373932166843586374531110744582450697168237422721956399997110339499145869745007157 : Int) * 1099511627776 < ((-1241362030101 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9071071307785653205829794658584604379238092171316401611474459468852920543004398886679572624343586896235574601885112047309203186656560198786033838614806663805000089241839992831 rfl
  have hBridge15 : (rdn (-q11EdgeS005G023082E2AtanPositive.hi)) = N3.frac (-1241362030101) 1099511627776 := root129_rdn_cert (-1241362030101 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G023082E2AtanPositive.lo) = N3.frac (-3329454235266499024123121641832565272954164270984274342900954517433771179532263894434787626435981826781756431322437451439363293738328108636812424595619182720234000634804107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3329454235266499024123121641832565272954164270984274342900954517433771179532263894434787626435981826781756431322437451439363293738328108636812424595619182720234000634804107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1241362030099 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (-3329454235266499024123121641832565272954164270984274342900954517433771179532263894434787626435981826781756431322437451439363293738328108636812424595619182720234000634804107151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1134783356681625925750593874592031642066005648934567981371060156998703239274395706481814917210597011192201728289523079181535387108066055135511831157578190405918827513668173823 rfl
  have hInt19 : (-3329454235266499024123121641832565272954164270984274342900954517433771179532263894434787626435981826781756431322437451439363293738328108636812424595619182720234000634804107151 : Int) * 1099511627776 ≤ (-1241362030099 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1814214241972008284944288723279952434165967170345629087474437036519103697906575600012523108965810043985032085440995788790668439314122095466231839347690647994081172486331826176 rfl
  have hBridge20 : (rup (-q11EdgeS005G023082E2AtanPositive.lo)) = N3.frac (-1241362030099) 1099511627776 := root129_rup_cert (-1241362030099 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G023082E2AtanValue.lo = N3.frac (-1241362030101) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G023082E2AtanValue.hi = N3.frac (-1241362030099) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1241362030101 : Int) * 1099511627776 = (-1241362030101 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G023082E2AtanPositive.hi)) = q11EdgeS005G023082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1241362030099 : Int) * 1099511627776 = (-1241362030099 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G023082E2AtanPositive.lo)) = q11EdgeS005G023082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G023082E2 : EV := ⟨⟨((-189349061377 : Rat) / 549755813888), ((-378698122749 : Rat) / 1099511627776)⟩, ⟨((1456762785719 : Rat) / 2199023255552), ((1456762785721 : Rat) / 2199023255552)⟩, ⟨((-1241362030101 : Rat) / 1099511627776), ((-1241362030099 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G023082E2AtU_exact : edge q11EdgeS005G023082E2U q11EdgeS005G023082Y = q11EdgeS005G023082E2 := by
  refine q11Edge082_exact q11EdgeS005G023082E2U q11EdgeS005G023082Y q11EdgeS005G023082E2LogArgument q11EdgeS005G023082E2AtanArgument q11EdgeS005G023082E2LogValue q11EdgeS005G023082E2AtanValue q11EdgeS005G023082E2
    q11EdgeS005G023082E2LogArgument_exact q11EdgeS005G023082E2AtanArgument_exact q11EdgeS005G023082E2LogValue_exact q11EdgeS005G023082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082E2U = N3.frac (-56475641133062963897159) (32210325147922502045000) := by simp only [q11EdgeS005G023082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (32210325147922502045000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-56475641133062963897159 : Int) * 1 < (0 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge19 : q11EdgeS005G023082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082E2LogValue.lo = N3.frac (1456762785719) (1099511627776) := by simp only [q11EdgeS005G023082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082E2LogValue.hi = N3.frac (1456762785721) (1099511627776) := by simp only [q11EdgeS005G023082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1456762785719 : Int) * (2199023255552 : Int) = (1456762785719 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.lo) = N3.frac (1456762785719) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1456762785721 : Int) * (2199023255552 : Int) = (1456762785721 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.hi) = N3.frac (1456762785721) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082E2AtanValue.lo = N3.frac (-1241362030101) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082E2AtanValue.hi = N3.frac (-1241362030099) (1099511627776) := by simp only [q11EdgeS005G023082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1456762785721 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-742260469831 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.hi) - (1 : Rat)) = N3.frac (-742260469831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (795856787294078611420149186560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-56475641133062963897159 : Int) * (-742260469831 : Int) * (795856787294078611420149186560000 : Int) = (471007145184654660341692473102361 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.hi) - (1 : Rat))) = N3.frac (471007145184654660341692473102361) (795856787294078611420149186560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (-1241362030101 : Int) * (55336917241541403450307248128 : Int) = (-51809074417975120710780234375 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082E2AtanValue.lo) = N3.frac (-51809074417975120710780234375) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (795856787294078611420149186560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((471007145184654660341692473102361 : Int) * 55336917241541403450307248128 + (-51809074417975120710780234375 : Int) * 795856787294078611420149186560000) * (70831254069172996416393277603840000 : Int) = (-24395979333573889739388069893889871 : Int) * 795856787294078611420149186560000 * 55336917241541403450307248128 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082E2AtanValue.lo)) = N3.frac (-24395979333573889739388069893889871) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1456762785719 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-742260469833 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.lo) - (1 : Rat)) = N3.frac (-742260469833) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-56475641133062963897159 : Int) * (-742260469833 : Int) * (70831254069172996416393277603840000 : Int) = (41919635921547216052676756033904447 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.lo) - (1 : Rat))) = N3.frac (41919635921547216052676756033904447) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (-1241362030099 : Int) * (55336917241541403450307248128 : Int) = (-51809074417891649373391640625 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082E2AtanValue.hi) = N3.frac (-51809074417891649373391640625) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((41919635921547216052676756033904447 : Int) * 55336917241541403450307248128 + (-51809074417891649373391640625 : Int) * 70831254069172996416393277603840000) * (70831254069172996416393277603840000 : Int) = (-24395979333354095145264543966095553 : Int) * 70831254069172996416393277603840000 * 55336917241541403450307248128 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082E2AtanValue.hi)) = N3.frac (-24395979333354095145264543966095553) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (70831254069172996416393277603840000 : Nat) := by decide +kernel
  have hInt79 : (-378698122754 : Int) * 70831254069172996416393277603840000 ≤ (-24395979333573889739388069893889871 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-24395979333573889739388069893889871 : Int) * 1099511627776 < ((-378698122754 : Int)+1) * 70831254069172996416393277603840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082E2AtanValue.lo))) = N3.frac (-378698122754) 1099511627776 := root129_rdn_cert (-378698122754 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70831254069172996416393277603840000 : Nat) := by decide +kernel
  have hInt83 : ((-378698122749 : Int)-1) * 70831254069172996416393277603840000 < (-24395979333354095145264543966095553 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-24395979333354095145264543966095553 : Int) * 1099511627776 ≤ (-378698122749 : Int) * 70831254069172996416393277603840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082E2AtanValue.hi))) = N3.frac (-378698122749) 1099511627776 := root129_rup_cert (-378698122749 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082E2.g.lo = N3.frac (-189349061377) (549755813888) := by simp only [q11EdgeS005G023082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-378698122754 : Int) * 549755813888 = (-189349061377 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082E2AtanValue.lo))) = q11EdgeS005G023082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082E2.g.hi = N3.frac (-378698122749) (1099511627776) := by simp only [q11EdgeS005G023082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-378698122749 : Int) * 1099511627776 = (-378698122749 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082E2AtanValue.hi))) = q11EdgeS005G023082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082E2.l.lo = N3.frac (1456762785719) (2199023255552) := by simp only [q11EdgeS005G023082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1456762785719 : Int) * 2199023255552 = (1456762785719 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.lo) = q11EdgeS005G023082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082E2.l.hi = N3.frac (1456762785721) (2199023255552) := by simp only [q11EdgeS005G023082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1456762785721 : Int) * 2199023255552 = (1456762785721 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082E2LogValue.hi) = q11EdgeS005G023082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082E2.a.lo = N3.frac (-1241362030101) (1099511627776) := by simp only [q11EdgeS005G023082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1241362030101 : Int) * 1099511627776 = (-1241362030101 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082E2AtanValue.lo = q11EdgeS005G023082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082E2.a.hi = N3.frac (-1241362030099) (1099511627776) := by simp only [q11EdgeS005G023082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1241362030099 : Int) * 1099511627776 = (-1241362030099 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082E2AtanValue.hi = q11EdgeS005G023082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082E2_exact : edge (q11EdgeS005G023082X - 2) q11EdgeS005G023082Y = q11EdgeS005G023082E2 := by
  rw [q11EdgeS005G023082E2U_exact]
  exact q11EdgeS005G023082E2AtU_exact

end Li2Lean.P0.Q11Data
end
