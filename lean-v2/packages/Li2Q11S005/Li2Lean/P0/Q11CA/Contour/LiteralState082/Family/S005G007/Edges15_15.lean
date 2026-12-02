/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G007.Coordinates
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

def q11EdgeS005G007082E2U : Rat := ((-3281581743416289559 : Rat) / 3904186467964045000)
def q11EdgeS005G007082E2LogArgument : Rat := ((30740267252023591251405139670932414481 : Rat) / 15242671976633564975087412762025000000)
def q11EdgeS005G007082E2AtanArgument : Rat := ((-3281581743416289559 : Rat) / 4468947137000000000)
theorem q11EdgeS005G007082E2U_exact : q11EdgeS005G007082X - 2 = q11EdgeS005G007082E2U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 1 - (2 : Int) * 3904186467964045000) * (3904186467964045000 : Int) = (-3281581743416289559 : Int) * 3904186467964045000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X - (2 : Rat)) = N3.frac (-3281581743416289559) (3904186467964045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082E2U = N3.frac (-3281581743416289559) (3904186467964045000) := by simp only [q11EdgeS005G007082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3281581743416289559 : Int) * 3904186467964045000 = (-3281581743416289559 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X - (2 : Rat)) = q11EdgeS005G007082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082E2LogArgument_exact : q11EdgeS005G007082E2U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082E2LogArgument := by
  have hBridge1 : q11EdgeS005G007082E2U = N3.frac (-3281581743416289559) (3904186467964045000) := by simp only [q11EdgeS005G007082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3281581743416289559 : Int) * (-3281581743416289559 : Int) * (15242671976633564975087412762025000000 : Int) = (10768778738723094482405139670932414481 : Int) * 3904186467964045000 * 3904186467964045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E2U * q11EdgeS005G007082E2U) = N3.frac (10768778738723094482405139670932414481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2U ^ 2) = (q11EdgeS005G007082E2U * q11EdgeS005G007082E2U) := pow_two q11EdgeS005G007082E2U
  have hBridge8 : (q11EdgeS005G007082E2U ^ 2) = N3.frac (10768778738723094482405139670932414481) (15242671976633564975087412762025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (609706879065342599003496510481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (893789427400000 : Int) * (893789427400000 : Int) * (609706879065342599003496510481 : Int) = (798859540532019870760000000000 : Int) * 780837293592809 * 780837293592809 := by decide +kernel
  have hBridge14 : (q11EdgeS005G007082Y * q11EdgeS005G007082Y) = N3.frac (798859540532019870760000000000) (609706879065342599003496510481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G007082Y ^ 2) = (q11EdgeS005G007082Y * q11EdgeS005G007082Y) := pow_two q11EdgeS005G007082Y
  have hBridge16 : (q11EdgeS005G007082Y ^ 2) = N3.frac (798859540532019870760000000000) (609706879065342599003496510481) := hBridge15.trans hBridge14
  have hInt17 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (609706879065342599003496510481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((10768778738723094482405139670932414481 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 15242671976633564975087412762025000000) * (15242671976633564975087412762025000000 : Int) = (30740267252023591251405139670932414481 : Int) * 15242671976633564975087412762025000000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082E2U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (30740267252023591251405139670932414481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082E2LogArgument = N3.frac (30740267252023591251405139670932414481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30740267252023591251405139670932414481 : Int) * 15242671976633564975087412762025000000 = (30740267252023591251405139670932414481 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082E2U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082E2AtanArgument_exact : q11EdgeS005G007082E2U / q11EdgeS005G007082Y = q11EdgeS005G007082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G007082E2U = N3.frac (-3281581743416289559) (3904186467964045000) := by simp only [q11EdgeS005G007082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3281581743416289559 : Int) * 780837293592809 * (4468947137000000000 : Int) = (-3281581743416289559 : Int) * 3904186467964045000 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E2U / q11EdgeS005G007082Y) = N3.frac (-3281581743416289559) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082E2AtanArgument = N3.frac (-3281581743416289559) (4468947137000000000) := by simp only [q11EdgeS005G007082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3281581743416289559 : Int) * 4468947137000000000 = (-3281581743416289559 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082E2U / q11EdgeS005G007082Y) = q11EdgeS005G007082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082E2LogK : Int := 1
def q11EdgeS005G007082E2LogDown : Rat := ((554352959513 : Rat) / 549755813888)
def q11EdgeS005G007082E2LogUp : Rat := ((1108705919027 : Rat) / 1099511627776)
def q11EdgeS005G007082E2LogY : Rat := ((4597145625 : Rat) / 1104108773401)
theorem q11EdgeS005G007082E2LogK_exact : logRed q11EdgeS005G007082E2LogArgument = q11EdgeS005G007082E2LogK := by
  have hBridge1 : q11EdgeS005G007082E2LogArgument = N3.frac (30740267252023591251405139670932414481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15242671976633564975087412762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3055189389981995841383174524607223921 : Int) * 30740267252023591251405139670932414481 + (-6161474739964566484306884569105375966 : Int) * 15242671976633564975087412762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082E2LogArgument.num = (30740267252023591251405139670932414481 : Int) ∧ q11EdgeS005G007082E2LogArgument.den = (15242671976633564975087412762025000000 : Nat) := N3.canonical hInt2 (3055189389981995841383174524607223921) (-6161474739964566484306884569105375966) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 30740267252023591251405139670932414481 := by decide +kernel
  have hInt6 : (30740267252023591251405139670932414481 : Nat) < 2 ^ (124 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 30740267252023591251405139670932414481 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 15242671976633564975087412762025000000 := by decide +kernel
  have hInt9 : (15242671976633564975087412762025000000 : Nat) < 2 ^ (123 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 15242671976633564975087412762025000000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30740267252023591251405139670932414481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (30740267252023591251405139670932414481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082E2LogArgument / pow2z (1 : Int)) = N3.frac (30740267252023591251405139670932414481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (30485343953267129950174825524050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (30740267252023591251405139670932414481 : Int) * 3 ≤ (4 : Int) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082E2LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (30485343953267129950174825524050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 30485343953267129950174825524050000000 ≤ (30740267252023591251405139670932414481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 123 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 30740267252023591251405139670932414481 : Int) - (Nat.log2 15242671976633564975087412762025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082E2LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G007082E2LogDown_exact : rdn (q11EdgeS005G007082E2LogArgument / pow2z q11EdgeS005G007082E2LogK) = q11EdgeS005G007082E2LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G007082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E2LogArgument = N3.frac (30740267252023591251405139670932414481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30740267252023591251405139670932414481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (30740267252023591251405139670932414481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E2LogArgument / pow2z q11EdgeS005G007082E2LogK) = N3.frac (30740267252023591251405139670932414481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30485343953267129950174825524050000000 : Nat) := by decide +kernel
  have hInt17 : (1108705919026 : Int) * 30485343953267129950174825524050000000 ≤ (30740267252023591251405139670932414481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (30740267252023591251405139670932414481 : Int) * 1099511627776 < ((1108705919026 : Int)+1) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082E2LogArgument / pow2z q11EdgeS005G007082E2LogK)) = N3.frac (1108705919026) 1099511627776 := root129_rdn_cert (1108705919026 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082E2LogDown = N3.frac (554352959513) (549755813888) := by simp only [q11EdgeS005G007082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1108705919026 : Int) * 549755813888 = (554352959513 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082E2LogArgument / pow2z q11EdgeS005G007082E2LogK)) = q11EdgeS005G007082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082E2LogUp_exact : rup (q11EdgeS005G007082E2LogArgument / pow2z q11EdgeS005G007082E2LogK) = q11EdgeS005G007082E2LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G007082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E2LogArgument = N3.frac (30740267252023591251405139670932414481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30740267252023591251405139670932414481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (30740267252023591251405139670932414481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E2LogArgument / pow2z q11EdgeS005G007082E2LogK) = N3.frac (30740267252023591251405139670932414481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30485343953267129950174825524050000000 : Nat) := by decide +kernel
  have hInt17 : ((1108705919027 : Int)-1) * 30485343953267129950174825524050000000 < (30740267252023591251405139670932414481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (30740267252023591251405139670932414481 : Int) * 1099511627776 ≤ (1108705919027 : Int) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082E2LogArgument / pow2z q11EdgeS005G007082E2LogK)) = N3.frac (1108705919027) 1099511627776 := root129_rup_cert (1108705919027 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082E2LogUp = N3.frac (1108705919027) (1099511627776) := by simp only [q11EdgeS005G007082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1108705919027 : Int) * 1099511627776 = (1108705919027 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082E2LogArgument / pow2z q11EdgeS005G007082E2LogK)) = q11EdgeS005G007082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082E2LogY_exact : logCoordinate q11EdgeS005G007082E2LogDown = q11EdgeS005G007082E2LogY := by
  have hBridge1 : q11EdgeS005G007082E2LogDown = N3.frac (554352959513) (549755813888) := by simp only [q11EdgeS005G007082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((554352959513 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (4597145625 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082E2LogDown - (1 : Rat)) = N3.frac (4597145625) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((554352959513 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1104108773401 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082E2LogDown + (1 : Rat)) = N3.frac (1104108773401) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4597145625 : Int) * 549755813888 * (1104108773401 : Int) = (4597145625 : Int) * 549755813888 * (1104108773401 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082E2LogDown - (1 : Rat)) / (q11EdgeS005G007082E2LogDown + (1 : Rat))) = N3.frac (4597145625) (1104108773401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082E2LogDown = ((q11EdgeS005G007082E2LogDown - (1 : Rat)) / (q11EdgeS005G007082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082E2LogDown = N3.frac (4597145625) (1104108773401) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4597145625 : Int) * 1104108773401 = (4597145625 : Int) * 1104108773401 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082E2LogDown = q11EdgeS005G007082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082E2LogH0 : Rat := ((207305986392620575990296655709082442376965154407022188383883972331188443690069509017847400891731458003194635638037710527452 : Rat) / 207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077)
def q11EdgeS005G007082E2LogH1 : Rat := ((170055283404835264481062205130726478757570619239226582715982817465113007637094329595500965934274477 : Rat) / 510160543615201193175306243292308781784327888124692082723235613513429210549776431400069948775323431)
def q11EdgeS005G007082E2LogH2 : Rat := ((139497771009784760605385163981323052029909720955427023097734506197483782752 : Rat) / 697480218056957278825460822110342807419159360255059782034597334754225554385)
def q11EdgeS005G007082E2LogH3 : Rat := ((16347298185692141841836414198703185384284618177111 : Rat) / 114429544346977239131703853373054568103344106927277)
def q11EdgeS005G007082E2LogH4 : Rat := ((13409808222242745525940436 : Rat) / 120686562166605015745573299)
def q11EdgeS005G007082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082E2LogP1 : Rat := ((21133747897456640625 : Rat) / 1219056183501060765106801)
def q11EdgeS005G007082E2LogP2 : Rat := ((446635300193252978305765551910400390625 : Rat) / 1486097978532171936775374719130578806536936453601)
def q11EdgeS005G007082E2LogP3 : Rat := ((9439077836389075646485769016458124810526907444000244140625 : Rat) / 1811636930018070854092106031455435863426387948714440992297655414946040401)
def q11EdgeS005G007082E2LogP4 : Rat := ((199483091378717203920324891638383194220317627056360818468965590000152587890625 : Rat) / 2208487201797407762663663390875795592139947567639359665468552439452074504544486716017618825867201)
def q11EdgeS005G007082E2LogP5 : Rat := ((4215825363003115622432995869915863324054588781272657976709233811802268974133767187595367431640625 : Rat) / 2692269979534084933508522556294242964437311356816768074687655781635052777327797630892620866230593284078602229690207934001)
def q11EdgeS005G007082E2LogP6 : Rat := ((89096190401411473518693767084019129346338893695131693454077379884553235683020370178297753227525390684604644775390625 : Rat) / 3282028366205300553260128371888436704161746187815208785359659640927870526880222740270047484424851005579722044560014503171735075335754468324240801)
theorem q11EdgeS005G007082E2LogH6_exact : hsum (q11EdgeS005G007082E2LogY ^ 2) 6 0 = q11EdgeS005G007082E2LogH6 := by
  have hBridge1 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge8 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082E2LogH5_exact : hsum (q11EdgeS005G007082E2LogY ^ 2) 5 1 = q11EdgeS005G007082E2LogH5 := by
  have hBridge1 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge8 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21133747897456640625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1219056183501060765106801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH6)) = q11EdgeS005G007082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082E2LogY ^ 2) 5 0 q11EdgeS005G007082E2LogH6 q11EdgeS005G007082E2LogH5 q11EdgeS005G007082E2LogH6_exact hBridge32
theorem q11EdgeS005G007082E2LogH4_exact : hsum (q11EdgeS005G007082E2LogY ^ 2) 4 2 = q11EdgeS005G007082E2LogH4 := by
  have hBridge1 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge8 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E2LogH4 = N3.frac (13409808222242745525940436) (120686562166605015745573299) := by simp only [q11EdgeS005G007082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13409618018511668416174811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21133747897456640625 : Int) * (1 : Int) * (13409618018511668416174811 : Int) = (21133747897456640625 : Int) * 1219056183501060765106801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH5) = N3.frac (21133747897456640625) (13409618018511668416174811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13409618018511668416174811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (120686562166605015745573299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13409618018511668416174811 + (21133747897456640625 : Int) * 9) * (120686562166605015745573299 : Int) = (13409808222242745525940436 : Int) * 9 * 13409618018511668416174811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH5)) = N3.frac (13409808222242745525940436) (120686562166605015745573299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120686562166605015745573299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (120686562166605015745573299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13409808222242745525940436 : Int) * 120686562166605015745573299 = (13409808222242745525940436 : Int) * 120686562166605015745573299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH5)) = q11EdgeS005G007082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082E2LogY ^ 2) 4 1 q11EdgeS005G007082E2LogH5 q11EdgeS005G007082E2LogH4 q11EdgeS005G007082E2LogH5_exact hBridge32
theorem q11EdgeS005G007082E2LogH3_exact : hsum (q11EdgeS005G007082E2LogY ^ 2) 3 3 = q11EdgeS005G007082E2LogH3 := by
  have hBridge1 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge8 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E2LogH3 = N3.frac (16347298185692141841836414198703185384284618177111) (114429544346977239131703853373054568103344106927277) := by simp only [q11EdgeS005G007082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082E2LogH4 = N3.frac (13409808222242745525940436) (120686562166605015745573299) := by simp only [q11EdgeS005G007082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (120686562166605015745573299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16347077763853891304529121910436366871906300989611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21133747897456640625 : Int) * (13409808222242745525940436 : Int) * (16347077763853891304529121910436366871906300989611 : Int) = (31488834035791043898898323831216054045312500 : Int) * 1219056183501060765106801 * 120686562166605015745573299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH4) = N3.frac (31488834035791043898898323831216054045312500) (16347077763853891304529121910436366871906300989611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16347077763853891304529121910436366871906300989611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (114429544346977239131703853373054568103344106927277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16347077763853891304529121910436366871906300989611 + (31488834035791043898898323831216054045312500 : Int) * 7) * (114429544346977239131703853373054568103344106927277 : Int) = (16347298185692141841836414198703185384284618177111 : Int) * 7 * 16347077763853891304529121910436366871906300989611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH4)) = N3.frac (16347298185692141841836414198703185384284618177111) (114429544346977239131703853373054568103344106927277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114429544346977239131703853373054568103344106927277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (114429544346977239131703853373054568103344106927277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16347298185692141841836414198703185384284618177111 : Int) * 114429544346977239131703853373054568103344106927277 = (16347298185692141841836414198703185384284618177111 : Int) * 114429544346977239131703853373054568103344106927277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH4)) = q11EdgeS005G007082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082E2LogY ^ 2) 3 2 q11EdgeS005G007082E2LogH4 q11EdgeS005G007082E2LogH3 q11EdgeS005G007082E2LogH4_exact hBridge32
theorem q11EdgeS005G007082E2LogH2_exact : hsum (q11EdgeS005G007082E2LogY ^ 2) 2 4 = q11EdgeS005G007082E2LogH2 := by
  have hBridge1 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge8 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E2LogH2 = N3.frac (139497771009784760605385163981323052029909720955427023097734506197483782752) (697480218056957278825460822110342807419159360255059782034597334754225554385) := by simp only [q11EdgeS005G007082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082E2LogH3 = N3.frac (16347298185692141841836414198703185384284618177111) (114429544346977239131703853373054568103344106927277) := by simp only [q11EdgeS005G007082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (114429544346977239131703853373054568103344106927277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (139496043611391455765092164422068561483831872051011956406919466950845110877 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21133747897456640625 : Int) * (16347298185692141841836414198703185384284618177111 : Int) * (139496043611391455765092164422068561483831872051011956406919466950845110877 : Int) = (345479678660968058599911850898109215569780883013338163007849327734375 : Int) * 1219056183501060765106801 * 114429544346977239131703853373054568103344106927277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH3) = N3.frac (345479678660968058599911850898109215569780883013338163007849327734375) (139496043611391455765092164422068561483831872051011956406919466950845110877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (139496043611391455765092164422068561483831872051011956406919466950845110877 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (697480218056957278825460822110342807419159360255059782034597334754225554385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 139496043611391455765092164422068561483831872051011956406919466950845110877 + (345479678660968058599911850898109215569780883013338163007849327734375 : Int) * 5) * (697480218056957278825460822110342807419159360255059782034597334754225554385 : Int) = (139497771009784760605385163981323052029909720955427023097734506197483782752 : Int) * 5 * 139496043611391455765092164422068561483831872051011956406919466950845110877 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH3)) = N3.frac (139497771009784760605385163981323052029909720955427023097734506197483782752) (697480218056957278825460822110342807419159360255059782034597334754225554385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (697480218056957278825460822110342807419159360255059782034597334754225554385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (697480218056957278825460822110342807419159360255059782034597334754225554385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (139497771009784760605385163981323052029909720955427023097734506197483782752 : Int) * 697480218056957278825460822110342807419159360255059782034597334754225554385 = (139497771009784760605385163981323052029909720955427023097734506197483782752 : Int) * 697480218056957278825460822110342807419159360255059782034597334754225554385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH3)) = q11EdgeS005G007082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082E2LogY ^ 2) 2 3 q11EdgeS005G007082E2LogH3 q11EdgeS005G007082E2LogH2 q11EdgeS005G007082E2LogH3_exact hBridge32
theorem q11EdgeS005G007082E2LogH1_exact : hsum (q11EdgeS005G007082E2LogY ^ 2) 1 5 = q11EdgeS005G007082E2LogH1 := by
  have hBridge1 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge8 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E2LogH1 = N3.frac (170055283404835264481062205130726478757570619239226582715982817465113007637094329595500965934274477) (510160543615201193175306243292308781784327888124692082723235613513429210549776431400069948775323431) := by simp only [q11EdgeS005G007082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082E2LogH2 = N3.frac (139497771009784760605385163981323052029909720955427023097734506197483782752) (697480218056957278825460822110342807419159360255059782034597334754225554385) := by simp only [q11EdgeS005G007082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (697480218056957278825460822110342807419159360255059782034597334754225554385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (170053514538400397725102081097436260594775962708230694241078537837809736849925477133356649591774477 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21133747897456640625 : Int) * (139497771009784760605385163981323052029909720955427023097734506197483782752 : Int) * (170053514538400397725102081097436260594775962708230694241078537837809736849925477133356649591774477 : Int) = (589622144955585320041344430072720931552176998629491634759875767756929056284154048105447500000 : Int) * 1219056183501060765106801 * 697480218056957278825460822110342807419159360255059782034597334754225554385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH2) = N3.frac (589622144955585320041344430072720931552176998629491634759875767756929056284154048105447500000) (170053514538400397725102081097436260594775962708230694241078537837809736849925477133356649591774477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (170053514538400397725102081097436260594775962708230694241078537837809736849925477133356649591774477 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (510160543615201193175306243292308781784327888124692082723235613513429210549776431400069948775323431 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 170053514538400397725102081097436260594775962708230694241078537837809736849925477133356649591774477 + (589622144955585320041344430072720931552176998629491634759875767756929056284154048105447500000 : Int) * 3) * (510160543615201193175306243292308781784327888124692082723235613513429210549776431400069948775323431 : Int) = (170055283404835264481062205130726478757570619239226582715982817465113007637094329595500965934274477 : Int) * 3 * 170053514538400397725102081097436260594775962708230694241078537837809736849925477133356649591774477 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH2)) = N3.frac (170055283404835264481062205130726478757570619239226582715982817465113007637094329595500965934274477) (510160543615201193175306243292308781784327888124692082723235613513429210549776431400069948775323431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510160543615201193175306243292308781784327888124692082723235613513429210549776431400069948775323431 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (510160543615201193175306243292308781784327888124692082723235613513429210549776431400069948775323431 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (170055283404835264481062205130726478757570619239226582715982817465113007637094329595500965934274477 : Int) * 510160543615201193175306243292308781784327888124692082723235613513429210549776431400069948775323431 = (170055283404835264481062205130726478757570619239226582715982817465113007637094329595500965934274477 : Int) * 510160543615201193175306243292308781784327888124692082723235613513429210549776431400069948775323431 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH2)) = q11EdgeS005G007082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082E2LogY ^ 2) 1 4 q11EdgeS005G007082E2LogH2 q11EdgeS005G007082E2LogH1 q11EdgeS005G007082E2LogH2_exact hBridge32
theorem q11EdgeS005G007082E2LogH0_exact : hsum (q11EdgeS005G007082E2LogY ^ 2) 0 6 = q11EdgeS005G007082E2LogH0 := by
  have hBridge1 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge8 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E2LogH0 = N3.frac (207305986392620575990296655709082442376965154407022188383883972331188443690069509017847400891731458003194635638037710527452) (207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077) := by simp only [q11EdgeS005G007082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082E2LogH1 = N3.frac (170055283404835264481062205130726478757570619239226582715982817465113007637094329595500965934274477) (510160543615201193175306243292308781784327888124692082723235613513429210549776431400069948775323431) := by simp only [q11EdgeS005G007082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (510160543615201193175306243292308781784327888124692082723235613513429210549776431400069948775323431 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21133747897456640625 : Int) * (170055283404835264481062205130726478757570619239226582715982817465113007637094329595500965934274477 : Int) * (207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 : Int) = (1197968496036110140418874425734115292179932131046632934477145289379835829091439115594191975775129142263951891699609375 : Int) * 1219056183501060765106801 * 510160543615201193175306243292308781784327888124692082723235613513429210549776431400069948775323431 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH1) = N3.frac (1197968496036110140418874425734115292179932131046632934477145289379835829091439115594191975775129142263951891699609375) (207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 + (1197968496036110140418874425734115292179932131046632934477145289379835829091439115594191975775129142263951891699609375 : Int) * 1) * (207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 : Int) = (207305986392620575990296655709082442376965154407022188383883972331188443690069509017847400891731458003194635638037710527452 : Int) * 1 * 207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH1)) = N3.frac (207305986392620575990296655709082442376965154407022188383883972331188443690069509017847400891731458003194635638037710527452) (207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (207305986392620575990296655709082442376965154407022188383883972331188443690069509017847400891731458003194635638037710527452 : Int) * 207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 = (207305986392620575990296655709082442376965154407022188383883972331188443690069509017847400891731458003194635638037710527452 : Int) * 207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082E2LogY ^ 2) * q11EdgeS005G007082E2LogH1)) = q11EdgeS005G007082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082E2LogY ^ 2) 0 5 q11EdgeS005G007082E2LogH1 q11EdgeS005G007082E2LogH0 q11EdgeS005G007082E2LogH1_exact hBridge32
theorem q11EdgeS005G007082E2LogP0_exact : (q11EdgeS005G007082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082E2LogP0 := by
  have hBridge1 : q11EdgeS005G007082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082E2LogP1_exact : (q11EdgeS005G007082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082E2LogP1 := by
  have hBridge1 : q11EdgeS005G007082E2LogP1 = N3.frac (21133747897456640625) (1219056183501060765106801) := by simp only [q11EdgeS005G007082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge10 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (21133747897456640625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1 * 1219056183501060765106801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E2LogP0 * (q11EdgeS005G007082E2LogY ^ 2)) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21133747897456640625 : Int) * 1219056183501060765106801 = (21133747897456640625 : Int) * 1219056183501060765106801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082E2LogP0 * (q11EdgeS005G007082E2LogY ^ 2)) = q11EdgeS005G007082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E2LogY ^ 2) 0 q11EdgeS005G007082E2LogP0 q11EdgeS005G007082E2LogP1 q11EdgeS005G007082E2LogP0_exact hBridge19
theorem q11EdgeS005G007082E2LogP2_exact : (q11EdgeS005G007082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082E2LogP2 := by
  have hBridge1 : q11EdgeS005G007082E2LogP2 = N3.frac (446635300193252978305765551910400390625) (1486097978532171936775374719130578806536936453601) := by simp only [q11EdgeS005G007082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E2LogP1 = N3.frac (21133747897456640625) (1219056183501060765106801) := by simp only [q11EdgeS005G007082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge10 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge9.trans hBridge8
  have hInt11 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1486097978532171936775374719130578806536936453601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21133747897456640625 : Int) * (21133747897456640625 : Int) * (1486097978532171936775374719130578806536936453601 : Int) = (446635300193252978305765551910400390625 : Int) * 1219056183501060765106801 * 1219056183501060765106801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E2LogP1 * (q11EdgeS005G007082E2LogY ^ 2)) = N3.frac (446635300193252978305765551910400390625) (1486097978532171936775374719130578806536936453601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1486097978532171936775374719130578806536936453601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1486097978532171936775374719130578806536936453601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (446635300193252978305765551910400390625 : Int) * 1486097978532171936775374719130578806536936453601 = (446635300193252978305765551910400390625 : Int) * 1486097978532171936775374719130578806536936453601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082E2LogP1 * (q11EdgeS005G007082E2LogY ^ 2)) = q11EdgeS005G007082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E2LogY ^ 2) 1 q11EdgeS005G007082E2LogP1 q11EdgeS005G007082E2LogP2 q11EdgeS005G007082E2LogP1_exact hBridge19
theorem q11EdgeS005G007082E2LogP3_exact : (q11EdgeS005G007082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082E2LogP3 := by
  have hBridge1 : q11EdgeS005G007082E2LogP3 = N3.frac (9439077836389075646485769016458124810526907444000244140625) (1811636930018070854092106031455435863426387948714440992297655414946040401) := by simp only [q11EdgeS005G007082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E2LogP2 = N3.frac (446635300193252978305765551910400390625) (1486097978532171936775374719130578806536936453601) := by simp only [q11EdgeS005G007082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge10 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge9.trans hBridge8
  have hInt11 : (1486097978532171936775374719130578806536936453601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1811636930018070854092106031455435863426387948714440992297655414946040401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (446635300193252978305765551910400390625 : Int) * (21133747897456640625 : Int) * (1811636930018070854092106031455435863426387948714440992297655414946040401 : Int) = (9439077836389075646485769016458124810526907444000244140625 : Int) * 1486097978532171936775374719130578806536936453601 * 1219056183501060765106801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E2LogP2 * (q11EdgeS005G007082E2LogY ^ 2)) = N3.frac (9439077836389075646485769016458124810526907444000244140625) (1811636930018070854092106031455435863426387948714440992297655414946040401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1811636930018070854092106031455435863426387948714440992297655414946040401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1811636930018070854092106031455435863426387948714440992297655414946040401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9439077836389075646485769016458124810526907444000244140625 : Int) * 1811636930018070854092106031455435863426387948714440992297655414946040401 = (9439077836389075646485769016458124810526907444000244140625 : Int) * 1811636930018070854092106031455435863426387948714440992297655414946040401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082E2LogP2 * (q11EdgeS005G007082E2LogY ^ 2)) = q11EdgeS005G007082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E2LogY ^ 2) 2 q11EdgeS005G007082E2LogP2 q11EdgeS005G007082E2LogP3 q11EdgeS005G007082E2LogP2_exact hBridge19
theorem q11EdgeS005G007082E2LogP4_exact : (q11EdgeS005G007082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082E2LogP4 := by
  have hBridge1 : q11EdgeS005G007082E2LogP4 = N3.frac (199483091378717203920324891638383194220317627056360818468965590000152587890625) (2208487201797407762663663390875795592139947567639359665468552439452074504544486716017618825867201) := by simp only [q11EdgeS005G007082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E2LogP3 = N3.frac (9439077836389075646485769016458124810526907444000244140625) (1811636930018070854092106031455435863426387948714440992297655414946040401) := by simp only [q11EdgeS005G007082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge10 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge9.trans hBridge8
  have hInt11 : (1811636930018070854092106031455435863426387948714440992297655414946040401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2208487201797407762663663390875795592139947567639359665468552439452074504544486716017618825867201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9439077836389075646485769016458124810526907444000244140625 : Int) * (21133747897456640625 : Int) * (2208487201797407762663663390875795592139947567639359665468552439452074504544486716017618825867201 : Int) = (199483091378717203920324891638383194220317627056360818468965590000152587890625 : Int) * 1811636930018070854092106031455435863426387948714440992297655414946040401 * 1219056183501060765106801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E2LogP3 * (q11EdgeS005G007082E2LogY ^ 2)) = N3.frac (199483091378717203920324891638383194220317627056360818468965590000152587890625) (2208487201797407762663663390875795592139947567639359665468552439452074504544486716017618825867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2208487201797407762663663390875795592139947567639359665468552439452074504544486716017618825867201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2208487201797407762663663390875795592139947567639359665468552439452074504544486716017618825867201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (199483091378717203920324891638383194220317627056360818468965590000152587890625 : Int) * 2208487201797407762663663390875795592139947567639359665468552439452074504544486716017618825867201 = (199483091378717203920324891638383194220317627056360818468965590000152587890625 : Int) * 2208487201797407762663663390875795592139947567639359665468552439452074504544486716017618825867201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082E2LogP3 * (q11EdgeS005G007082E2LogY ^ 2)) = q11EdgeS005G007082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E2LogY ^ 2) 3 q11EdgeS005G007082E2LogP3 q11EdgeS005G007082E2LogP4 q11EdgeS005G007082E2LogP3_exact hBridge19
theorem q11EdgeS005G007082E2LogP5_exact : (q11EdgeS005G007082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082E2LogP5 := by
  have hBridge1 : q11EdgeS005G007082E2LogP5 = N3.frac (4215825363003115622432995869915863324054588781272657976709233811802268974133767187595367431640625) (2692269979534084933508522556294242964437311356816768074687655781635052777327797630892620866230593284078602229690207934001) := by simp only [q11EdgeS005G007082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E2LogP4 = N3.frac (199483091378717203920324891638383194220317627056360818468965590000152587890625) (2208487201797407762663663390875795592139947567639359665468552439452074504544486716017618825867201) := by simp only [q11EdgeS005G007082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge10 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge9.trans hBridge8
  have hInt11 : (2208487201797407762663663390875795592139947567639359665468552439452074504544486716017618825867201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2692269979534084933508522556294242964437311356816768074687655781635052777327797630892620866230593284078602229690207934001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (199483091378717203920324891638383194220317627056360818468965590000152587890625 : Int) * (21133747897456640625 : Int) * (2692269979534084933508522556294242964437311356816768074687655781635052777327797630892620866230593284078602229690207934001 : Int) = (4215825363003115622432995869915863324054588781272657976709233811802268974133767187595367431640625 : Int) * 2208487201797407762663663390875795592139947567639359665468552439452074504544486716017618825867201 * 1219056183501060765106801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E2LogP4 * (q11EdgeS005G007082E2LogY ^ 2)) = N3.frac (4215825363003115622432995869915863324054588781272657976709233811802268974133767187595367431640625) (2692269979534084933508522556294242964437311356816768074687655781635052777327797630892620866230593284078602229690207934001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2692269979534084933508522556294242964437311356816768074687655781635052777327797630892620866230593284078602229690207934001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2692269979534084933508522556294242964437311356816768074687655781635052777327797630892620866230593284078602229690207934001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4215825363003115622432995869915863324054588781272657976709233811802268974133767187595367431640625 : Int) * 2692269979534084933508522556294242964437311356816768074687655781635052777327797630892620866230593284078602229690207934001 = (4215825363003115622432995869915863324054588781272657976709233811802268974133767187595367431640625 : Int) * 2692269979534084933508522556294242964437311356816768074687655781635052777327797630892620866230593284078602229690207934001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082E2LogP4 * (q11EdgeS005G007082E2LogY ^ 2)) = q11EdgeS005G007082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E2LogY ^ 2) 4 q11EdgeS005G007082E2LogP4 q11EdgeS005G007082E2LogP5 q11EdgeS005G007082E2LogP4_exact hBridge19
theorem q11EdgeS005G007082E2LogP6_exact : (q11EdgeS005G007082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082E2LogP6 := by
  have hBridge1 : q11EdgeS005G007082E2LogP6 = N3.frac (89096190401411473518693767084019129346338893695131693454077379884553235683020370178297753227525390684604644775390625) (3282028366205300553260128371888436704161746187815208785359659640927870526880222740270047484424851005579722044560014503171735075335754468324240801) := by simp only [q11EdgeS005G007082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E2LogP5 = N3.frac (4215825363003115622432995869915863324054588781272657976709233811802268974133767187595367431640625) (2692269979534084933508522556294242964437311356816768074687655781635052777327797630892620866230593284078602229690207934001) := by simp only [q11EdgeS005G007082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge10 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge9.trans hBridge8
  have hInt11 : (2692269979534084933508522556294242964437311356816768074687655781635052777327797630892620866230593284078602229690207934001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3282028366205300553260128371888436704161746187815208785359659640927870526880222740270047484424851005579722044560014503171735075335754468324240801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4215825363003115622432995869915863324054588781272657976709233811802268974133767187595367431640625 : Int) * (21133747897456640625 : Int) * (3282028366205300553260128371888436704161746187815208785359659640927870526880222740270047484424851005579722044560014503171735075335754468324240801 : Int) = (89096190401411473518693767084019129346338893695131693454077379884553235683020370178297753227525390684604644775390625 : Int) * 2692269979534084933508522556294242964437311356816768074687655781635052777327797630892620866230593284078602229690207934001 * 1219056183501060765106801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E2LogP5 * (q11EdgeS005G007082E2LogY ^ 2)) = N3.frac (89096190401411473518693767084019129346338893695131693454077379884553235683020370178297753227525390684604644775390625) (3282028366205300553260128371888436704161746187815208785359659640927870526880222740270047484424851005579722044560014503171735075335754468324240801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3282028366205300553260128371888436704161746187815208785359659640927870526880222740270047484424851005579722044560014503171735075335754468324240801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3282028366205300553260128371888436704161746187815208785359659640927870526880222740270047484424851005579722044560014503171735075335754468324240801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (89096190401411473518693767084019129346338893695131693454077379884553235683020370178297753227525390684604644775390625 : Int) * 3282028366205300553260128371888436704161746187815208785359659640927870526880222740270047484424851005579722044560014503171735075335754468324240801 = (89096190401411473518693767084019129346338893695131693454077379884553235683020370178297753227525390684604644775390625 : Int) * 3282028366205300553260128371888436704161746187815208785359659640927870526880222740270047484424851005579722044560014503171735075335754468324240801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082E2LogP5 * (q11EdgeS005G007082E2LogY ^ 2)) = q11EdgeS005G007082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E2LogY ^ 2) 5 q11EdgeS005G007082E2LogP5 q11EdgeS005G007082E2LogP6 q11EdgeS005G007082E2LogP5_exact hBridge19
def q11EdgeS005G007082E2LogPositive : QI := ⟨((385639723471 : Rat) / 549755813888), ((24102482717 : Rat) / 34359738368)⟩
theorem q11EdgeS005G007082E2LogPositive_exact : logPos q11EdgeS005G007082E2LogArgument q11EdgeS005G007082E2LogK = q11EdgeS005G007082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082E2LogArgument q11EdgeS005G007082E2LogK q11EdgeS005G007082E2LogDown q11EdgeS005G007082E2LogUp q11EdgeS005G007082E2LogY q11EdgeS005G007082E2LogH0 q11EdgeS005G007082E2LogP6 q11EdgeS005G007082E2LogPositive
    q11EdgeS005G007082E2LogDown_exact q11EdgeS005G007082E2LogUp_exact q11EdgeS005G007082E2LogY_exact q11EdgeS005G007082E2LogH0_exact q11EdgeS005G007082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082E2LogDown = N3.frac (554352959513) (549755813888) := by simp only [q11EdgeS005G007082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082E2LogUp = N3.frac (1108705919027) (1099511627776) := by simp only [q11EdgeS005G007082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082E2LogY = N3.frac (4597145625) (1104108773401) := by simp only [q11EdgeS005G007082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082E2LogH0 = N3.frac (207305986392620575990296655709082442376965154407022188383883972331188443690069509017847400891731458003194635638037710527452) (207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077) := by simp only [q11EdgeS005G007082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082E2LogP6 = N3.frac (89096190401411473518693767084019129346338893695131693454077379884553235683020370178297753227525390684604644775390625) (3282028366205300553260128371888436704161746187815208785359659640927870526880222740270047484424851005579722044560014503171735075335754468324240801) := by simp only [q11EdgeS005G007082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (554352959513 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1104108773401 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1104108773401 ≤ (4597145625 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G007082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4597145625 : Int) * (207305986392620575990296655709082442376965154407022188383883972331188443690069509017847400891731458003194635638037710527452 : Int) * (228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877 : Int) = (953015808381145213198772313245139622737579960359691522606898023909944004960361899327295225927044370834257455246874144536292404197500 : Int) * 1104108773401 * 207304788424124539880156236834656708261672974474891141750949495185899063854240417578731806699755682874052371686146010918077 := by decide +kernel
  have hBridge21 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogH0) = N3.frac (953015808381145213198772313245139622737579960359691522606898023909944004960361899327295225927044370834257455246874144536292404197500) (228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (953015808381145213198772313245139622737579960359691522606898023909944004960361899327295225927044370834257455246874144536292404197500 : Int) * (228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877 : Int) = (1906031616762290426397544626490279245475159920719383045213796047819888009920723798654590451854088741668514910493748289072584808395000 : Int) * 1 * 228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogH0)) = N3.frac (1906031616762290426397544626490279245475159920719383045213796047819888009920723798654590451854088741668514910493748289072584808395000) (228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3282028366205300553260128371888436704161746187815208785359659640927870526880222740270047484424851005579722044560014503171735075335754468324240801 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3623716313678222434804587008365541019447452695334937944056172892771715224948662329005229135528347895732808313537677477827714838081888194260382418746667734201 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4597145625 : Int) * (89096190401411473518693767084019129346338893695131693454077379884553235683020370178297753227525390684604644775390625 : Int) * (3623716313678222434804587008365541019447452695334937944056172892771715224948662329005229135528347895732808313537677477827714838081888194260382418746667734201 : Int) = (409588161908015749311266407065067547890830954917914748361252965347736912499790981551041986197247979362145997583866119384765625 : Int) * 1104108773401 * 3282028366205300553260128371888436704161746187815208785359659640927870526880222740270047484424851005579722044560014503171735075335754468324240801 := by decide +kernel
  have hBridge31 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogP6) = N3.frac (409588161908015749311266407065067547890830954917914748361252965347736912499790981551041986197247979362145997583866119384765625) (3623716313678222434804587008365541019447452695334937944056172892771715224948662329005229135528347895732808313537677477827714838081888194260382418746667734201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1104108773401 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4597145625 : Int) * (4597145625 : Int) * (1219056183501060765106801 : Int) = (21133747897456640625 : Int) * 1104108773401 * 1104108773401 := by decide +kernel
  have hBridge36 : (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) = N3.frac (21133747897456640625) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G007082E2LogY ^ 2) = (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogY) := pow_two q11EdgeS005G007082E2LogY
  have hBridge38 : (q11EdgeS005G007082E2LogY ^ 2) = N3.frac (21133747897456640625) (1219056183501060765106801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1219056183501060765106801 - (21133747897456640625 : Int) * 1) * (1219056183501060765106801 : Int) = (1219035049753163308466176 : Int) * 1 * 1219056183501060765106801 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G007082E2LogY ^ 2)) = N3.frac (1219035049753163308466176) (1219056183501060765106801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3623716313678222434804587008365541019447452695334937944056172892771715224948662329005229135528347895732808313537677477827714838081888194260382418746667734201 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1219056183501060765106801 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3623653492367718734116747131998602206607515183730728902378460691292009425625806719162864186028340648518549587513737049076173401512320388209850927052882968576 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1219035049753163308466176 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (409588161908015749311266407065067547890830954917914748361252965347736912499790981551041986197247979362145997583866119384765625 : Int) * 1219056183501060765106801 * (3623653492367718734116747131998602206607515183730728902378460691292009425625806719162864186028340648518549587513737049076173401512320388209850927052882968576 : Int) = (409588161908015749311266407065067547890830954917914748361252965347736912499790981551041986197247979362145997583866119384765625 : Int) * 3623716313678222434804587008365541019447452695334937944056172892771715224948662329005229135528347895732808313537677477827714838081888194260382418746667734201 * (1219035049753163308466176 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogP6) / ((1 : Rat) - (q11EdgeS005G007082E2LogY ^ 2))) = N3.frac (409588161908015749311266407065067547890830954917914748361252965347736912499790981551041986197247979362145997583866119384765625) (3623653492367718734116747131998602206607515183730728902378460691292009425625806719162864186028340648518549587513737049076173401512320388209850927052882968576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3623653492367718734116747131998602206607515183730728902378460691292009425625806719162864186028340648518549587513737049076173401512320388209850927052882968576 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1811826746183859367058373565999301103303757591865364451189230345646004712812903359581432093014170324259274793756868524538086700756160194104925463526441484288 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (409588161908015749311266407065067547890830954917914748361252965347736912499790981551041986197247979362145997583866119384765625 : Int) * (1811826746183859367058373565999301103303757591865364451189230345646004712812903359581432093014170324259274793756868524538086700756160194104925463526441484288 : Int) = (409588161908015749311266407065067547890830954917914748361252965347736912499790981551041986197247979362145997583866119384765625 : Int) * 1 * 3623653492367718734116747131998602206607515183730728902378460691292009425625806719162864186028340648518549587513737049076173401512320388209850927052882968576 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogP6) / ((1 : Rat) - (q11EdgeS005G007082E2LogY ^ 2)))) = N3.frac (409588161908015749311266407065067547890830954917914748361252965347736912499790981551041986197247979362145997583866119384765625) (1811826746183859367058373565999301103303757591865364451189230345646004712812903359581432093014170324259274793756868524538086700756160194104925463526441484288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G007082E2LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082E2LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G007082E2LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G007082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1108705919027 : Int) * 549755813888 - (554352959513 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G007082E2LogUp - q11EdgeS005G007082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1108705919026 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (554352959513 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1108705919026 : Int) = (1 : Int) * 1099511627776 * (554352959513 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G007082E2LogUp - q11EdgeS005G007082E2LogDown) / q11EdgeS005G007082E2LogDown) = N3.frac (1) (1108705919026) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1811826746183859367058373565999301103303757591865364451189230345646004712812903359581432093014170324259274793756868524538086700756160194104925463526441484288 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1906031616762290426397544626490279245475159920719383045213796047819888009920723798654590451854088741668514910493748289072584808395000 : Int) * 1811826746183859367058373565999301103303757591865364451189230345646004712812903359581432093014170324259274793756868524538086700756160194104925463526441484288 - (409588161908015749311266407065067547890830954917914748361252965347736912499790981551041986197247979362145997583866119384765625 : Int) * 228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877) * (139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176 : Int) = (1161759673385460504908791404674135208439502543503801047170302551754275432694901389445322557874575178595250586498132198279872689634132890767555141956546806875 : Int) * 228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877 * 1811826746183859367058373565999301103303757591865364451189230345646004712812903359581432093014170324259274793756868524538086700756160194104925463526441484288 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogP6) / ((1 : Rat) - (q11EdgeS005G007082E2LogY ^ 2))))) = N3.frac (1161759673385460504908791404674135208439502543503801047170302551754275432694901389445322557874575178595250586498132198279872689634132890767555141956546806875) (139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G007082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (66523866394117913848636038104031650998301188742462664957795494372721845095917491287121902066274220928175048408164442248073900202858130906142835946815488000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1161759673385460504908791404674135208439502543503801047170302551754275432694901389445322557874575178595250586498132198279872689634132890767555141956546806875 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176) * (66523866394117913848636038104031650998301188742462664957795494372721845095917491287121902066274220928175048408164442248073900202858130906142835946815488000000000000000000000 : Int) = (46664800612201441182672914804618381982770122342883256350217260596006341512874798731951291085365308476145982433596029339692376365530063626544985267668232324855482015364334871 : Int) * 139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogP6) / ((1 : Rat) - (q11EdgeS005G007082E2LogY ^ 2))))) + ((q11EdgeS005G007082E2LogK : Rat) * L2.lo)) = N3.frac (46664800612201441182672914804618381982770122342883256350217260596006341512874798731951291085365308476145982433596029339692376365530063626544985267668232324855482015364334871) (66523866394117913848636038104031650998301188742462664957795494372721845095917491287121902066274220928175048408164442248073900202858130906142835946815488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1811826746183859367058373565999301103303757591865364451189230345646004712812903359581432093014170324259274793756868524538086700756160194104925463526441484288 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1906031616762290426397544626490279245475159920719383045213796047819888009920723798654590451854088741668514910493748289072584808395000 : Int) * 1811826746183859367058373565999301103303757591865364451189230345646004712812903359581432093014170324259274793756868524538086700756160194104925463526441484288 + (409588161908015749311266407065067547890830954917914748361252965347736912499790981551041986197247979362145997583866119384765625 : Int) * 228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877) * (139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176 : Int) = (1161759673385460504908791404737211785373336968897736073858322954129463399752260260692955514538126663120218397656992664154248878455903374395470524341800713125 : Int) * 228887035667113969484342810191752873005712050787663240591641266556803169863499562905411613440411880904449106472625614259747150367669877 * 1811826746183859367058373565999301103303757591865364451189230345646004712812903359581432093014170324259274793756868524538086700756160194104925463526441484288 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogP6) / ((1 : Rat) - (q11EdgeS005G007082E2LogY ^ 2))))) = N3.frac (1161759673385460504908791404737211785373336968897736073858322954129463399752260260692955514538126663120218397656992664154248878455903374395470524341800713125) (139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1108705919026 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1161759673385460504908791404737211785373336968897736073858322954129463399752260260692955514538126663120218397656992664154248878455903374395470524341800713125 : Int) * 1108705919026 + (1 : Int) * 139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176) * (139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176 : Int) = (1161759673511292483490377330067131062663105170942353607212064350430580702897922742724682030607123478626799271033563008243381541815586607682937596014036564901 : Int) * 139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176 * 1108705919026 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogP6) / ((1 : Rat) - (q11EdgeS005G007082E2LogY ^ 2))))) + ((q11EdgeS005G007082E2LogUp - q11EdgeS005G007082E2LogDown) / q11EdgeS005G007082E2LogDown)) = N3.frac (1161759673511292483490377330067131062663105170942353607212064350430580702897922742724682030607123478626799271033563008243381541815586607682937596014036564901) (139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G007082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (66523866394117913848636038104031650998301188742462664957795494372721845095917491287121902066274220928175048408164442248073900202858130906142835946815488000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1161759673511292483490377330067131062663105170942353607212064350430580702897922742724682030607123478626799271033563008243381541815586607682937596014036564901 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176) * (66523866394117913848636038104031650998301188742462664957795494372721845095917491287121902066274220928175048408164442248073900202858130906142835946815488000000000000000000000 : Int) = (46664800612261442545817358595459080713947975637265589507277955830901064610172749519445045393884262685816678194178725264895448441994112295074884449995366501573277988518181609 : Int) * 139510659456157171263494764581946184954389334573633062741570736614742362886593558687770271162091114967964159119278876389432675958224334946079260691535994290176 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogP6) / ((1 : Rat) - (q11EdgeS005G007082E2LogY ^ 2))))) + ((q11EdgeS005G007082E2LogUp - q11EdgeS005G007082E2LogDown) / q11EdgeS005G007082E2LogDown)) + ((q11EdgeS005G007082E2LogK : Rat) * L2.hi)) = N3.frac (46664800612261442545817358595459080713947975637265589507277955830901064610172749519445045393884262685816678194178725264895448441994112295074884449995366501573277988518181609) (66523866394117913848636038104031650998301188742462664957795494372721845095917491287121902066274220928175048408164442248073900202858130906142835946815488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (66523866394117913848636038104031650998301188742462664957795494372721845095917491287121902066274220928175048408164442248073900202858130906142835946815488000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (771279446942 : Int) * 66523866394117913848636038104031650998301188742462664957795494372721845095917491287121902066274220928175048408164442248073900202858130906142835946815488000000000000000000000 ≤ (46664800612201441182672914804618381982770122342883256350217260596006341512874798731951291085365308476145982433596029339692376365530063626544985267668232324855482015364334871 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (46664800612201441182672914804618381982770122342883256350217260596006341512874798731951291085365308476145982433596029339692376365530063626544985267668232324855482015364334871 : Int) * 1099511627776 < ((771279446942 : Int)+1) * 66523866394117913848636038104031650998301188742462664957795494372721845095917491287121902066274220928175048408164442248073900202858130906142835946815488000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogP6) / ((1 : Rat) - (q11EdgeS005G007082E2LogY ^ 2))))) + ((q11EdgeS005G007082E2LogK : Rat) * L2.lo))) = N3.frac (771279446942) 1099511627776 := root129_rdn_cert (771279446942 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (66523866394117913848636038104031650998301188742462664957795494372721845095917491287121902066274220928175048408164442248073900202858130906142835946815488000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((771279446944 : Int)-1) * 66523866394117913848636038104031650998301188742462664957795494372721845095917491287121902066274220928175048408164442248073900202858130906142835946815488000000000000000000000 < (46664800612261442545817358595459080713947975637265589507277955830901064610172749519445045393884262685816678194178725264895448441994112295074884449995366501573277988518181609 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (46664800612261442545817358595459080713947975637265589507277955830901064610172749519445045393884262685816678194178725264895448441994112295074884449995366501573277988518181609 : Int) * 1099511627776 ≤ (771279446944 : Int) * 66523866394117913848636038104031650998301188742462664957795494372721845095917491287121902066274220928175048408164442248073900202858130906142835946815488000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogP6) / ((1 : Rat) - (q11EdgeS005G007082E2LogY ^ 2))))) + ((q11EdgeS005G007082E2LogUp - q11EdgeS005G007082E2LogDown) / q11EdgeS005G007082E2LogDown)) + ((q11EdgeS005G007082E2LogK : Rat) * L2.hi))) = N3.frac (771279446944) 1099511627776 := root129_rup_cert (771279446944 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G007082E2LogPositive.lo = N3.frac (385639723471) (549755813888) := by simp only [q11EdgeS005G007082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G007082E2LogPositive.hi = N3.frac (24102482717) (34359738368) := by simp only [q11EdgeS005G007082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (771279446942 : Int) * 549755813888 = (385639723471 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogP6) / ((1 : Rat) - (q11EdgeS005G007082E2LogY ^ 2))))) + ((q11EdgeS005G007082E2LogK : Rat) * L2.lo))) = q11EdgeS005G007082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (771279446944 : Int) * 34359738368 = (24102482717 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082E2LogY * q11EdgeS005G007082E2LogP6) / ((1 : Rat) - (q11EdgeS005G007082E2LogY ^ 2))))) + ((q11EdgeS005G007082E2LogUp - q11EdgeS005G007082E2LogDown) / q11EdgeS005G007082E2LogDown)) + ((q11EdgeS005G007082E2LogK : Rat) * L2.hi))) = q11EdgeS005G007082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G007082E2LogValue : QI := ⟨((385639723471 : Rat) / 549755813888), ((24102482717 : Rat) / 34359738368)⟩
theorem q11EdgeS005G007082E2LogValue_exact : logI q11EdgeS005G007082E2LogArgument = q11EdgeS005G007082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082E2LogArgument q11EdgeS005G007082E2LogK q11EdgeS005G007082E2LogPositive q11EdgeS005G007082E2LogValue q11EdgeS005G007082E2LogK_exact q11EdgeS005G007082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082E2LogArgument = N3.frac (30740267252023591251405139670932414481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15242671976633564975087412762025000000 < (30740267252023591251405139670932414481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082E2LogPositive.lo = N3.frac (385639723471) (549755813888) := by simp only [q11EdgeS005G007082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082E2LogPositive.hi = N3.frac (24102482717) (34359738368) := by simp only [q11EdgeS005G007082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082E2LogValue.lo = N3.frac (385639723471) (549755813888) := by simp only [q11EdgeS005G007082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082E2LogValue.hi = N3.frac (24102482717) (34359738368) := by simp only [q11EdgeS005G007082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (385639723471 : Int) * 549755813888 = (385639723471 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082E2LogPositive.lo = q11EdgeS005G007082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (24102482717 : Int) * 34359738368 = (24102482717 : Int) * 34359738368 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082E2LogPositive.hi = q11EdgeS005G007082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082E2AtanMagnitude : Rat := ((3281581743416289559 : Rat) / 4468947137000000000)
def q11EdgeS005G007082E2AtanReduced : Rat := ((3281581743416289559 : Rat) / 4468947137000000000)
def q11EdgeS005G007082E2AtanRatio : Rat := ((-280514437334841764 : Rat) / 27720533778248868677)
def q11EdgeS005G007082E2AtanDown : Rat := ((-11126368925 : Rat) / 1099511627776)
def q11EdgeS005G007082E2AtanUp : Rat := ((-2781592231 : Rat) / 274877906944)
def q11EdgeS005G007082E2AtanIndex : Nat := 3
theorem q11EdgeS005G007082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082E2AtanArgument = q11EdgeS005G007082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082E2AtanArgument = N3.frac (-3281581743416289559) (4468947137000000000) := by simp only [q11EdgeS005G007082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3281581743416289559 : Int) * 1 < (0 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G007082E2AtanArgument) = N3.frac (3281581743416289559) (4468947137000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3281581743416289559) (4468947137000000000))
  have hBridge8 : q11EdgeS005G007082E2AtanMagnitude = N3.frac (3281581743416289559) (4468947137000000000) := by simp only [q11EdgeS005G007082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3281581743416289559 : Int) * 4468947137000000000 = (3281581743416289559 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G007082E2AtanArgument) = q11EdgeS005G007082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G007082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082E2AtanMagnitude = q11EdgeS005G007082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G007082E2AtanMagnitude = N3.frac (3281581743416289559) (4468947137000000000) := by simp only [q11EdgeS005G007082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3281581743416289559 : Int) * 1 ≤ (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082E2AtanReduced = N3.frac (3281581743416289559) (4468947137000000000) := by simp only [q11EdgeS005G007082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3281581743416289559 : Int) * 4468947137000000000 = (3281581743416289559 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082E2AtanMagnitude = q11EdgeS005G007082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082E2AtanIndex_exact : atIdx q11EdgeS005G007082E2AtanReduced = q11EdgeS005G007082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G007082E2AtanReduced = N3.frac (3281581743416289559) (4468947137000000000) := by simp only [q11EdgeS005G007082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4468947137000000000 ≤ (3281581743416289559 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4468947137000000000 ≤ (3281581743416289559 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 4468947137000000000 ≤ (3281581743416289559 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G007082E2AtanIndex]
theorem q11EdgeS005G007082E2AtanRatio_exact : (q11EdgeS005G007082E2AtanReduced - (q11EdgeS005G007082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082E2AtanReduced * ((q11EdgeS005G007082E2AtanIndex : Rat) / 4)) = q11EdgeS005G007082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G007082E2AtanReduced = N3.frac (3281581743416289559) (4468947137000000000) := by simp only [q11EdgeS005G007082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G007082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G007082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G007082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3281581743416289559 : Int) * 4 - (3 : Int) * 4468947137000000000) * (4468947137000000000 : Int) = (-70128609333710441 : Int) * 4468947137000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082E2AtanReduced - ((q11EdgeS005G007082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-70128609333710441) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3281581743416289559 : Int) * (3 : Int) * (17875788548000000000 : Int) = (9844745230248868677 : Int) * 4468947137000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082E2AtanReduced * ((q11EdgeS005G007082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (9844745230248868677) (17875788548000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 17875788548000000000 + (9844745230248868677 : Int) * 1) * (17875788548000000000 : Int) = (27720533778248868677 : Int) * 1 * 17875788548000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082E2AtanReduced * ((q11EdgeS005G007082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (27720533778248868677) (17875788548000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (17875788548000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27720533778248868677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27720533778248868677 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-70128609333710441 : Int) * 17875788548000000000 * (27720533778248868677 : Int) = (-280514437334841764 : Int) * 4468947137000000000 * (27720533778248868677 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082E2AtanReduced - ((q11EdgeS005G007082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082E2AtanReduced * ((q11EdgeS005G007082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-280514437334841764) (27720533778248868677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082E2AtanRatio = N3.frac (-280514437334841764) (27720533778248868677) := by simp only [q11EdgeS005G007082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (27720533778248868677 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (27720533778248868677 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-280514437334841764 : Int) * 27720533778248868677 = (-280514437334841764 : Int) * 27720533778248868677 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082E2AtanReduced - ((q11EdgeS005G007082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082E2AtanReduced * ((q11EdgeS005G007082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082E2AtanDown_exact : rdn q11EdgeS005G007082E2AtanRatio = q11EdgeS005G007082E2AtanDown := by
  have hBridge1 : q11EdgeS005G007082E2AtanRatio = N3.frac (-280514437334841764) (27720533778248868677) := by simp only [q11EdgeS005G007082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (27720533778248868677 : Nat) := by decide +kernel
  have hInt3 : (-11126368925 : Int) * 27720533778248868677 ≤ (-280514437334841764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-280514437334841764 : Int) * 1099511627776 < ((-11126368925 : Int)+1) * 27720533778248868677 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082E2AtanRatio) = N3.frac (-11126368925) 1099511627776 := root129_rdn_cert (-11126368925 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-11126368925 : Int) * 1099511627776 = (-11126368925 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082E2AtanRatio) = q11EdgeS005G007082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082E2AtanUp_exact : rup q11EdgeS005G007082E2AtanRatio = q11EdgeS005G007082E2AtanUp := by
  have hBridge1 : q11EdgeS005G007082E2AtanRatio = N3.frac (-280514437334841764) (27720533778248868677) := by simp only [q11EdgeS005G007082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (27720533778248868677 : Nat) := by decide +kernel
  have hInt3 : ((-11126368924 : Int)-1) * 27720533778248868677 < (-280514437334841764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-280514437334841764 : Int) * 1099511627776 ≤ (-11126368924 : Int) * 27720533778248868677 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082E2AtanRatio) = N3.frac (-11126368924) 1099511627776 := root129_rup_cert (-11126368924 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082E2AtanUp = N3.frac (-2781592231) (274877906944) := by simp only [q11EdgeS005G007082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-11126368924 : Int) * 274877906944 = (-2781592231 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082E2AtanRatio) = q11EdgeS005G007082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082E2AtanH0 : Rat := ((255634012381194653986020086655576433082520879408645434411564637832791848028023882333192496060079190924467888425926353083599 : Rat) / (99 * 2 ^ 400))
def q11EdgeS005G007082E2AtanH1 : Rat := ((70483241672885048663941289899539641780803879421428280216323147557363840970273903385976594718750633 : Rat) / (99 * 2 ^ 320))
def q11EdgeS005G007082E2AtanH2 : Rat := ((174905066224852749819300671966412692011828437545019258714261010198935004699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G007082E2AtanH3 : Rat := ((144677139219390348344060038408989220225574371333999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G007082E2AtanH4 : Rat := ((13297069850991824070867311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G007082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082E2AtanP1 : Rat := ((123796085455205655625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G007082E2AtanP2 : Rat := ((15325470774032581279678645162986094140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G007082E2AtanP3 : Rat := ((1897233289583394196323783715809084524779634419166174072265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G007082E2AtanP4 : Rat := ((234870054445726805974990254654305202737377227257376358999345789466674957275390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G007082E2AtanP5 : Rat := ((29075993331032000679904918132838618716917291443534826042312152412881166718496619236016178131103515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G007082E2AtanP6 : Rat := ((3599494155103427301090116564442494955282838224867341955647761972749019339992675738462677222969962943387091159820556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G007082E2AtanH6_exact : hsum (-q11EdgeS005G007082E2AtanDown ^ 2) 6 0 = q11EdgeS005G007082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge8 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (-123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082E2AtanH5_exact : hsum (-q11EdgeS005G007082E2AtanDown ^ 2) 5 1 = q11EdgeS005G007082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge8 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (-123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-123796085455205655625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH6)) = q11EdgeS005G007082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082E2AtanDown ^ 2) 5 0 q11EdgeS005G007082E2AtanH6 q11EdgeS005G007082E2AtanH5 q11EdgeS005G007082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2afa3a11d1815bfa : q11EdgeS005G007082E2AtanH4 = N3.frac (13297069850991824070867311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanH4_exact : hsum (-q11EdgeS005G007082E2AtanDown ^ 2) 4 2 = q11EdgeS005G007082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge8 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (-123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E2AtanH4 = N3.frac (13297069850991824070867311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2afa3a11d1815bfa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-123796085455205655625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-123796085455205655625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH5) = N3.frac (-123796085455205655625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-123796085455205655625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297069850991824070867311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH5)) = N3.frac (13297069850991824070867311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297069850991824070867311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297069850991824070867311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH5)) = q11EdgeS005G007082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082E2AtanDown ^ 2) 4 1 q11EdgeS005G007082E2AtanH5 q11EdgeS005G007082E2AtanH4 q11EdgeS005G007082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ecead1302b394fe9 : q11EdgeS005G007082E2AtanH3 = N3.frac (144677139219390348344060038408989220225574371333999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanH3_exact : hsum (-q11EdgeS005G007082E2AtanDown ^ 2) 3 3 = q11EdgeS005G007082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge8 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (-123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E2AtanH3 = N3.frac (144677139219390348344060038408989220225574371333999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ecead1302b394fe9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082E2AtanH4 = N3.frac (13297069850991824070867311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2afa3a11d1815bfa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-123796085455205655625 : Int) * (13297069850991824070867311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1646125195577222586394289988971245766135774375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH4) = N3.frac (-1646125195577222586394289988971245766135774375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1646125195577222586394289988971245766135774375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144677139219390348344060038408989220225574371333999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH4)) = N3.frac (144677139219390348344060038408989220225574371333999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144677139219390348344060038408989220225574371333999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144677139219390348344060038408989220225574371333999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH4)) = q11EdgeS005G007082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082E2AtanDown ^ 2) 3 2 q11EdgeS005G007082E2AtanH4 q11EdgeS005G007082E2AtanH3 q11EdgeS005G007082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f4fe0d58289f975d : q11EdgeS005G007082E2AtanH2 = N3.frac (174905066224852749819300671966412692011828437545019258714261010198935004699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanH2_exact : hsum (-q11EdgeS005G007082E2AtanDown ^ 2) 2 4 = q11EdgeS005G007082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge8 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (-123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E2AtanH2 = N3.frac (174905066224852749819300671966412692011828437545019258714261010198935004699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4fe0d58289f975d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082E2AtanH3 = N3.frac (144677139219390348344060038408989220225574371333999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ecead1302b394fe9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-123796085455205655625 : Int) * (144677139219390348344060038408989220225574371333999 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-2558637641459761889156121427248211018493649133403627955600745806870625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH3) = N3.frac (-2558637641459761889156121427248211018493649133403627955600745806870625) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-2558637641459761889156121427248211018493649133403627955600745806870625 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174905066224852749819300671966412692011828437545019258714261010198935004699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH3)) = N3.frac (174905066224852749819300671966412692011828437545019258714261010198935004699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174905066224852749819300671966412692011828437545019258714261010198935004699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174905066224852749819300671966412692011828437545019258714261010198935004699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH3)) = q11EdgeS005G007082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082E2AtanDown ^ 2) 2 3 q11EdgeS005G007082E2AtanH3 q11EdgeS005G007082E2AtanH2 q11EdgeS005G007082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ecc4f6d798511278 : q11EdgeS005G007082E2AtanH1 = N3.frac (70483241672885048663941289899539641780803879421428280216323147557363840970273903385976594718750633) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanH1_exact : hsum (-q11EdgeS005G007082E2AtanDown ^ 2) 1 5 = q11EdgeS005G007082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge8 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (-123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E2AtanH1 = N3.frac (70483241672885048663941289899539641780803879421428280216323147557363840970273903385976594718750633) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ecc4f6d798511278
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082E2AtanH2 = N3.frac (174905066224852749819300671966412692011828437545019258714261010198935004699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4fe0d58289f975d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-123796085455205655625 : Int) * (174905066224852749819300671966412692011828437545019258714261010198935004699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-4330512504984055094426404055578001085369816341261191929225500769409980487234764781154150156375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH2) = N3.frac (-4330512504984055094426404055578001085369816341261191929225500769409980487234764781154150156375) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-4330512504984055094426404055578001085369816341261191929225500769409980487234764781154150156375 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70483241672885048663941289899539641780803879421428280216323147557363840970273903385976594718750633 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH2)) = N3.frac (70483241672885048663941289899539641780803879421428280216323147557363840970273903385976594718750633) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70483241672885048663941289899539641780803879421428280216323147557363840970273903385976594718750633 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70483241672885048663941289899539641780803879421428280216323147557363840970273903385976594718750633 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH2)) = q11EdgeS005G007082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082E2AtanDown ^ 2) 1 4 q11EdgeS005G007082E2AtanH2 q11EdgeS005G007082E2AtanH1 q11EdgeS005G007082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f59e944dc88847de : q11EdgeS005G007082E2AtanH0 = N3.frac (255634012381194653986020086655576433082520879408645434411564637832791848028023882333192496060079190924467888425926353083599) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanH0_exact : hsum (-q11EdgeS005G007082E2AtanDown ^ 2) 0 6 = q11EdgeS005G007082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge8 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (-123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E2AtanH0 = N3.frac (255634012381194653986020086655576433082520879408645434411564637832791848028023882333192496060079190924467888425926353083599) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f59e944dc88847de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082E2AtanH1 = N3.frac (70483241672885048663941289899539641780803879421428280216323147557363840970273903385976594718750633) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ecc4f6d798511278
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-123796085455205655625 : Int) * (70483241672885048663941289899539641780803879421428280216323147557363840970273903385976594718750633 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-8725549409296389915911372721742476119994081447693358670638464732266551643395935142393914654454387686525599375648760625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH1) = N3.frac (-8725549409296389915911372721742476119994081447693358670638464732266551643395935142393914654454387686525599375648760625) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-8725549409296389915911372721742476119994081447693358670638464732266551643395935142393914654454387686525599375648760625 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255634012381194653986020086655576433082520879408645434411564637832791848028023882333192496060079190924467888425926353083599 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH1)) = N3.frac (255634012381194653986020086655576433082520879408645434411564637832791848028023882333192496060079190924467888425926353083599) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255634012381194653986020086655576433082520879408645434411564637832791848028023882333192496060079190924467888425926353083599 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255634012381194653986020086655576433082520879408645434411564637832791848028023882333192496060079190924467888425926353083599 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082E2AtanDown ^ 2)) * q11EdgeS005G007082E2AtanH1)) = q11EdgeS005G007082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082E2AtanDown ^ 2) 0 5 q11EdgeS005G007082E2AtanH1 q11EdgeS005G007082E2AtanH0 q11EdgeS005G007082E2AtanH1_exact hBridge33
theorem q11EdgeS005G007082E2AtanP0_exact : (q11EdgeS005G007082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G007082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4e5d996e2d0b5610 : q11EdgeS005G007082E2AtanP1 = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanP1_exact : (q11EdgeS005G007082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G007082E2AtanP1 = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e5d996e2d0b5610
  have hBridge2 : q11EdgeS005G007082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge10 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (123796085455205655625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082E2AtanP0 * (q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123796085455205655625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (123796085455205655625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082E2AtanP0 * (q11EdgeS005G007082E2AtanDown ^ 2)) = q11EdgeS005G007082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E2AtanDown ^ 2) 0 q11EdgeS005G007082E2AtanP0 q11EdgeS005G007082E2AtanP1 q11EdgeS005G007082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_99a2c3a092446bba : q11EdgeS005G007082E2AtanP2 = N3.frac (15325470774032581279678645162986094140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanP2_exact : (q11EdgeS005G007082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G007082E2AtanP2 = N3.frac (15325470774032581279678645162986094140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99a2c3a092446bba
  have hBridge2 : q11EdgeS005G007082E2AtanP1 = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e5d996e2d0b5610
  have hBridge3 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge10 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123796085455205655625 : Int) * (123796085455205655625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15325470774032581279678645162986094140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082E2AtanP1 * (q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (15325470774032581279678645162986094140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15325470774032581279678645162986094140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15325470774032581279678645162986094140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082E2AtanP1 * (q11EdgeS005G007082E2AtanDown ^ 2)) = q11EdgeS005G007082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E2AtanDown ^ 2) 1 q11EdgeS005G007082E2AtanP1 q11EdgeS005G007082E2AtanP2 q11EdgeS005G007082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_452d68f9b315f9b4 : q11EdgeS005G007082E2AtanP3 = N3.frac (1897233289583394196323783715809084524779634419166174072265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanP3_exact : (q11EdgeS005G007082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G007082E2AtanP3 = N3.frac (1897233289583394196323783715809084524779634419166174072265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_452d68f9b315f9b4
  have hBridge2 : q11EdgeS005G007082E2AtanP2 = N3.frac (15325470774032581279678645162986094140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99a2c3a092446bba
  have hBridge3 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge10 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15325470774032581279678645162986094140625 : Int) * (123796085455205655625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1897233289583394196323783715809084524779634419166174072265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082E2AtanP2 * (q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (1897233289583394196323783715809084524779634419166174072265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1897233289583394196323783715809084524779634419166174072265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1897233289583394196323783715809084524779634419166174072265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082E2AtanP2 * (q11EdgeS005G007082E2AtanDown ^ 2)) = q11EdgeS005G007082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E2AtanDown ^ 2) 2 q11EdgeS005G007082E2AtanP2 q11EdgeS005G007082E2AtanP3 q11EdgeS005G007082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_01062042322f925f : q11EdgeS005G007082E2AtanP4 = N3.frac (234870054445726805974990254654305202737377227257376358999345789466674957275390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanP4_exact : (q11EdgeS005G007082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G007082E2AtanP4 = N3.frac (234870054445726805974990254654305202737377227257376358999345789466674957275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01062042322f925f
  have hBridge2 : q11EdgeS005G007082E2AtanP3 = N3.frac (1897233289583394196323783715809084524779634419166174072265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_452d68f9b315f9b4
  have hBridge3 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge10 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1897233289583394196323783715809084524779634419166174072265625 : Int) * (123796085455205655625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (234870054445726805974990254654305202737377227257376358999345789466674957275390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082E2AtanP3 * (q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (234870054445726805974990254654305202737377227257376358999345789466674957275390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234870054445726805974990254654305202737377227257376358999345789466674957275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (234870054445726805974990254654305202737377227257376358999345789466674957275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082E2AtanP3 * (q11EdgeS005G007082E2AtanDown ^ 2)) = q11EdgeS005G007082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E2AtanDown ^ 2) 3 q11EdgeS005G007082E2AtanP3 q11EdgeS005G007082E2AtanP4 q11EdgeS005G007082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8d25e14cd525e048 : q11EdgeS005G007082E2AtanP5 = N3.frac (29075993331032000679904918132838618716917291443534826042312152412881166718496619236016178131103515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanP5_exact : (q11EdgeS005G007082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G007082E2AtanP5 = N3.frac (29075993331032000679904918132838618716917291443534826042312152412881166718496619236016178131103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d25e14cd525e048
  have hBridge2 : q11EdgeS005G007082E2AtanP4 = N3.frac (234870054445726805974990254654305202737377227257376358999345789466674957275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01062042322f925f
  have hBridge3 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge10 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234870054445726805974990254654305202737377227257376358999345789466674957275390625 : Int) * (123796085455205655625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (29075993331032000679904918132838618716917291443534826042312152412881166718496619236016178131103515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082E2AtanP4 * (q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (29075993331032000679904918132838618716917291443534826042312152412881166718496619236016178131103515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29075993331032000679904918132838618716917291443534826042312152412881166718496619236016178131103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (29075993331032000679904918132838618716917291443534826042312152412881166718496619236016178131103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082E2AtanP4 * (q11EdgeS005G007082E2AtanDown ^ 2)) = q11EdgeS005G007082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E2AtanDown ^ 2) 4 q11EdgeS005G007082E2AtanP4 q11EdgeS005G007082E2AtanP5 q11EdgeS005G007082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f6edf9d7d0b4689d : q11EdgeS005G007082E2AtanP6 = N3.frac (3599494155103427301090116564442494955282838224867341955647761972749019339992675738462677222969962943387091159820556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanP6_exact : (q11EdgeS005G007082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G007082E2AtanP6 = N3.frac (3599494155103427301090116564442494955282838224867341955647761972749019339992675738462677222969962943387091159820556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f6edf9d7d0b4689d
  have hBridge2 : q11EdgeS005G007082E2AtanP5 = N3.frac (29075993331032000679904918132838618716917291443534826042312152412881166718496619236016178131103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d25e14cd525e048
  have hBridge3 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11126368925 : Int) * (-11126368925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123796085455205655625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E2AtanDown ^ 2) = (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanDown) := pow_two q11EdgeS005G007082E2AtanDown
  have hBridge10 : (q11EdgeS005G007082E2AtanDown ^ 2) = N3.frac (123796085455205655625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29075993331032000679904918132838618716917291443534826042312152412881166718496619236016178131103515625 : Int) * (123796085455205655625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3599494155103427301090116564442494955282838224867341955647761972749019339992675738462677222969962943387091159820556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082E2AtanP5 * (q11EdgeS005G007082E2AtanDown ^ 2)) = N3.frac (3599494155103427301090116564442494955282838224867341955647761972749019339992675738462677222969962943387091159820556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3599494155103427301090116564442494955282838224867341955647761972749019339992675738462677222969962943387091159820556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3599494155103427301090116564442494955282838224867341955647761972749019339992675738462677222969962943387091159820556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082E2AtanP5 * (q11EdgeS005G007082E2AtanDown ^ 2)) = q11EdgeS005G007082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E2AtanDown ^ 2) 5 q11EdgeS005G007082E2AtanP5 q11EdgeS005G007082E2AtanP6 q11EdgeS005G007082E2AtanP5_exact hBridge19
def q11EdgeS005G007082E2AtanSeries : QI := ⟨((-44700779671060151293651006587743605757876429172260092193426282837729357282767827154237375779753463484051715862195004032280739369978097747288372607746322923975 : Rat) / (1287 * 2 ^ 520)), ((-44700779667042460909394316656194107336875694735314716070150772620782931704431128758114899667164279003142623016865599832185692508985921502198432058983396998713 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS005G007082E2AtanShifted : QI := ⟨((1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837 : Rat) / (613689422607421875 * 2 ^ 520)), ((1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G007082E2AtanPositive : QI := ⟨((1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837 : Rat) / (613689422607421875 * 2 ^ 520)), ((1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G007082E2AtanValue : QI := ⟨((-696410962445 : Rat) / 1099511627776), ((-696410962443 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f455c898c8dd9616 : q11EdgeS005G007082E2AtanSeries.lo = N3.frac (-44700779671060151293651006587743605757876429172260092193426282837729357282767827154237375779753463484051715862195004032280739369978097747288372607746322923975) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eff1cef6f0aa6f45 : q11EdgeS005G007082E2AtanSeries.hi = N3.frac (-44700779667042460909394316656194107336875694735314716070150772620782931704431128758114899667164279003142623016865599832185692508985921502198432058983396998713) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanSeries_exact : atser q11EdgeS005G007082E2AtanRatio = q11EdgeS005G007082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082E2AtanRatio q11EdgeS005G007082E2AtanDown q11EdgeS005G007082E2AtanUp q11EdgeS005G007082E2AtanH0 q11EdgeS005G007082E2AtanP6 q11EdgeS005G007082E2AtanSeries
    q11EdgeS005G007082E2AtanDown_exact q11EdgeS005G007082E2AtanUp_exact q11EdgeS005G007082E2AtanH0_exact q11EdgeS005G007082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082E2AtanDown = N3.frac (-11126368925) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082E2AtanUp = N3.frac (-2781592231) (274877906944) := by simp only [q11EdgeS005G007082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082E2AtanH0 = N3.frac (255634012381194653986020086655576433082520879408645434411564637832791848028023882333192496060079190924467888425926353083599) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f59e944dc88847de
  have hBridge7 : q11EdgeS005G007082E2AtanP6 = N3.frac (3599494155103427301090116564442494955282838224867341955647761972749019339992675738462677222969962943387091159820556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f6edf9d7d0b4689d
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-11126368925 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-11126368925 : Int) * (255634012381194653986020086655576433082520879408645434411564637832791848028023882333192496060079190924467888425926353083599 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (-2844278331531189452486181276590412803011702273316024937779958447011654563892327453549889484206050042941141535942594139287933840761075 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanH0) = N3.frac (-2844278331531189452486181276590412803011702273316024937779958447011654563892327453549889484206050042941141535942594139287933840761075) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G007082E2AtanDown) = N3.frac (11126368925) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11126368925) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11126368925 : Int) * (3599494155103427301090116564442494955282838224867341955647761972749019339992675738462677222969962943387091159820556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (40049299913061903683845691567240735819928235810966155782667987059391385608718517064032559125958291901703665326769649982452392578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G007082E2AtanDown) * q11EdgeS005G007082E2AtanP6) = N3.frac (40049299913061903683845691567240735819928235810966155782667987059391385608718517064032559125958291901703665326769649982452392578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (40049299913061903683845691567240735819928235810966155782667987059391385608718517064032559125958291901703665326769649982452392578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (40049299913061903683845691567240735819928235810966155782667987059391385608718517064032559125958291901703665326769649982452392578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G007082E2AtanDown) * q11EdgeS005G007082E2AtanP6) / (13 : Rat)) = N3.frac (40049299913061903683845691567240735819928235810966155782667987059391385608718517064032559125958291901703665326769649982452392578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-2844278331531189452486181276590412803011702273316024937779958447011654563892327453549889484206050042941141535942594139287933840761075 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (40049299913061903683845691567240735819928235810966155782667987059391385608718517064032559125958291901703665326769649982452392578125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-44700779671060151293651006587743605757876429172260092193426282837729357282767827154237375779753463484051715862195004032280739369978097747288372607746322923975 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanH0) - (((-q11EdgeS005G007082E2AtanDown) * q11EdgeS005G007082E2AtanP6) / (13 : Rat))) = N3.frac (-44700779671060151293651006587743605757876429172260092193426282837729357282767827154237375779753463484051715862195004032280739369978097747288372607746322923975) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-2844278331531189452486181276590412803011702273316024937779958447011654563892327453549889484206050042941141535942594139287933840761075 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (40049299913061903683845691567240735819928235810966155782667987059391385608718517064032559125958291901703665326769649982452392578125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-44700779671060151293650998657982222971619499770813161879760590491938666711468982185975938020259112957785337183748297092538942832652363046897676082172592455225 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanH0) + (((-q11EdgeS005G007082E2AtanDown) * q11EdgeS005G007082E2AtanP6) / (13 : Rat))) = N3.frac (-44700779671060151293650998657982222971619499770813161879760590491938666711468982185975938020259112957785337183748297092538942832652363046897676082172592455225) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-2781592231 : Int) * 1099511627776 - (-11126368925 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G007082E2AtanUp - q11EdgeS005G007082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-44700779671060151293650998657982222971619499770813161879760590491938666711468982185975938020259112957785337183748297092538942832652363046897676082172592455225 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-44700779667042460909394316656194107336875694735314716070150772620782931704431128758114899667164279003142623016865599832185692508985921502198432058983396998713 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanH0) + (((-q11EdgeS005G007082E2AtanDown) * q11EdgeS005G007082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G007082E2AtanUp - q11EdgeS005G007082E2AtanDown)) = N3.frac (-44700779667042460909394316656194107336875694735314716070150772620782931704431128758114899667164279003142623016865599832185692508985921502198432058983396998713) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G007082E2AtanSeries.lo = N3.frac (-44700779671060151293651006587743605757876429172260092193426282837729357282767827154237375779753463484051715862195004032280739369978097747288372607746322923975) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f455c898c8dd9616
  have hBridge53 : q11EdgeS005G007082E2AtanSeries.hi = N3.frac (-44700779667042460909394316656194107336875694735314716070150772620782931704431128758114899667164279003142623016865599832185692508985921502198432058983396998713) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eff1cef6f0aa6f45
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-44700779671060151293651006587743605757876429172260092193426282837729357282767827154237375779753463484051715862195004032280739369978097747288372607746322923975 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-44700779671060151293651006587743605757876429172260092193426282837729357282767827154237375779753463484051715862195004032280739369978097747288372607746322923975 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanH0) - (((-q11EdgeS005G007082E2AtanDown) * q11EdgeS005G007082E2AtanP6) / (13 : Rat))) = q11EdgeS005G007082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-44700779667042460909394316656194107336875694735314716070150772620782931704431128758114899667164279003142623016865599832185692508985921502198432058983396998713 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-44700779667042460909394316656194107336875694735314716070150772620782931704431128758114899667164279003142623016865599832185692508985921502198432058983396998713 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G007082E2AtanDown * q11EdgeS005G007082E2AtanH0) + (((-q11EdgeS005G007082E2AtanDown) * q11EdgeS005G007082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G007082E2AtanUp - q11EdgeS005G007082E2AtanDown)) = q11EdgeS005G007082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c80b5d9465a5d605 : q11EdgeS005G007082E2AtanShifted.lo = N3.frac (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ca7651d7ab8bba3 : q11EdgeS005G007082E2AtanShifted.hi = N3.frac (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanShifted_exact : atanS q11EdgeS005G007082E2AtanReduced = q11EdgeS005G007082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082E2AtanReduced q11EdgeS005G007082E2AtanRatio q11EdgeS005G007082E2AtanIndex q11EdgeS005G007082E2AtanSeries q11EdgeS005G007082E2AtanShifted
    q11EdgeS005G007082E2AtanIndex_exact q11EdgeS005G007082E2AtanRatio_exact q11EdgeS005G007082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082E2AtanSeries.lo = N3.frac (-44700779671060151293651006587743605757876429172260092193426282837729357282767827154237375779753463484051715862195004032280739369978097747288372607746322923975) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f455c898c8dd9616
  have hBridge9 : q11EdgeS005G007082E2AtanSeries.hi = N3.frac (-44700779667042460909394316656194107336875694735314716070150772620782931704431128758114899667164279003142623016865599832185692508985921502198432058983396998713) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eff1cef6f0aa6f45
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-44700779671060151293651006587743605757876429172260092193426282837729357282767827154237375779753463484051715862195004032280739369978097747288372607746322923975 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G007082E2AtanSeries.lo) = N3.frac (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-44700779667042460909394316656194107336875694735314716070150772620782931704431128758114899667164279003142623016865599832185692508985921502198432058983396998713 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G007082E2AtanSeries.hi) = N3.frac (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082E2AtanShifted.lo = N3.frac (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c80b5d9465a5d605
  have hBridge21 : q11EdgeS005G007082E2AtanShifted.hi = N3.frac (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ca7651d7ab8bba3
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G007082E2AtanSeries.lo) = q11EdgeS005G007082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G007082E2AtanSeries.hi) = q11EdgeS005G007082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_74780a7221d96a7a : q11EdgeS005G007082E2AtanPositive.lo = N3.frac (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc8cbd74c90b8e1d : q11EdgeS005G007082E2AtanPositive.hi = N3.frac (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E2AtanPositive_exact : atanP q11EdgeS005G007082E2AtanMagnitude = q11EdgeS005G007082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082E2AtanMagnitude q11EdgeS005G007082E2AtanReduced q11EdgeS005G007082E2AtanShifted q11EdgeS005G007082E2AtanPositive
    q11EdgeS005G007082E2AtanReduced_exact q11EdgeS005G007082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082E2AtanMagnitude = N3.frac (3281581743416289559) (4468947137000000000) := by simp only [q11EdgeS005G007082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3281581743416289559 : Int) * 1 ≤ (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082E2AtanShifted.lo = N3.frac (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c80b5d9465a5d605
  have hBridge10 : q11EdgeS005G007082E2AtanShifted.hi = N3.frac (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ca7651d7ab8bba3
  have hBridge11 : q11EdgeS005G007082E2AtanPositive.lo = N3.frac (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74780a7221d96a7a
  have hBridge12 : q11EdgeS005G007082E2AtanPositive.hi = N3.frac (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc8cbd74c90b8e1d
  have hInt13 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G007082E2AtanShifted.lo = q11EdgeS005G007082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G007082E2AtanShifted.hi = q11EdgeS005G007082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G007082E2AtanValue_exact : atanI q11EdgeS005G007082E2AtanArgument = q11EdgeS005G007082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082E2AtanArgument q11EdgeS005G007082E2AtanMagnitude q11EdgeS005G007082E2AtanPositive q11EdgeS005G007082E2AtanValue
    q11EdgeS005G007082E2AtanMagnitude_exact q11EdgeS005G007082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082E2AtanArgument = N3.frac (-3281581743416289559) (4468947137000000000) := by simp only [q11EdgeS005G007082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3281581743416289559 : Int) * 1 < (0 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082E2AtanPositive.lo = N3.frac (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74780a7221d96a7a
  have hBridge10 : q11EdgeS005G007082E2AtanPositive.hi = N3.frac (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc8cbd74c90b8e1d
  have hBridge11 : (-q11EdgeS005G007082E2AtanPositive.hi) = N3.frac (-1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-696410962445 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (-1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1943571705794699669046747614514719512882813569028233169414885016939933512267816658527195233324270905245664865199802366888911937319409299515401560226762832477493557925754437632 rfl
  have hInt14 : (-1334173024798636779762148972157154076330764599098442336621910141278607563789320385031114762978654761823503603672780088412033513611889958644099054418178683856560971514702493043 : Int) * 1099511627776 < ((-696410962445 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 162855150386467624306739955393840541568595587600479022617612978429928585718591417540189071087448419880930716036282538805519367267867950914415347277000623522506442074245562367 rfl
  have hBridge15 : (rdn (-q11EdgeS005G007082E2AtanPositive.hi)) = N3.frac (-696410962445) 1099511627776 := root129_rdn_cert (-696410962445 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G007082E2AtanPositive.lo) = N3.frac (-1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-696410962443 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (-1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1943571708110744647956320970626657738665365230265511754506621277905331311768243325106651237679660195017414966483928674644483288727274414880770025706664416092602944278377791487 rfl
  have hInt19 : (-1334173024796720995694673563972223491531669641936942239033090450654089816573438066709835059289506061037652144181958702930092797327437236963821788608146438418197232793233885837 : Int) * 1099511627776 ≤ (-696410962443 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 162855148070422645397166599281902315786043926363200437525876717464530786218164750960733066732059130109180614752156231049948015860002835549046881797099039907397055721622208512 rfl
  have hBridge20 : (rup (-q11EdgeS005G007082E2AtanPositive.lo)) = N3.frac (-696410962443) 1099511627776 := root129_rup_cert (-696410962443 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G007082E2AtanValue.lo = N3.frac (-696410962445) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G007082E2AtanValue.hi = N3.frac (-696410962443) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-696410962445 : Int) * 1099511627776 = (-696410962445 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G007082E2AtanPositive.hi)) = q11EdgeS005G007082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-696410962443 : Int) * 1099511627776 = (-696410962443 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G007082E2AtanPositive.lo)) = q11EdgeS005G007082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G007082E2 : EV := ⟨⟨((-197120392381 : Rat) / 1099511627776), ((-197120392377 : Rat) / 1099511627776)⟩, ⟨((385639723471 : Rat) / 1099511627776), ((24102482717 : Rat) / 68719476736)⟩, ⟨((-696410962445 : Rat) / 1099511627776), ((-696410962443 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082E2AtU_exact : edge q11EdgeS005G007082E2U q11EdgeS005G007082Y = q11EdgeS005G007082E2 := by
  refine q11Edge082_exact q11EdgeS005G007082E2U q11EdgeS005G007082Y q11EdgeS005G007082E2LogArgument q11EdgeS005G007082E2AtanArgument q11EdgeS005G007082E2LogValue q11EdgeS005G007082E2AtanValue q11EdgeS005G007082E2
    q11EdgeS005G007082E2LogArgument_exact q11EdgeS005G007082E2AtanArgument_exact q11EdgeS005G007082E2LogValue_exact q11EdgeS005G007082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082E2U = N3.frac (-3281581743416289559) (3904186467964045000) := by simp only [q11EdgeS005G007082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (3904186467964045000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-3281581743416289559 : Int) * 1 < (0 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge19 : q11EdgeS005G007082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082E2LogValue.lo = N3.frac (385639723471) (549755813888) := by simp only [q11EdgeS005G007082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082E2LogValue.hi = N3.frac (24102482717) (34359738368) := by simp only [q11EdgeS005G007082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (385639723471 : Int) * (1099511627776 : Int) = (385639723471 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.lo) = N3.frac (385639723471) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (24102482717 : Int) * (68719476736 : Int) = (24102482717 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.hi) = N3.frac (24102482717) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082E2AtanValue.lo = N3.frac (-696410962445) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082E2AtanValue.hi = N3.frac (-696410962443) (1099511627776) := by simp only [q11EdgeS005G007082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((24102482717 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-44616994019 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.hi) - (1 : Rat)) = N3.frac (-44616994019) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (268293651158261199661957120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3281581743416289559 : Int) * (-44616994019 : Int) * (268293651158261199661957120000 : Int) = (146414313018864183881075147621 : Int) * 3904186467964045000 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.hi) - (1 : Rat))) = N3.frac (146414313018864183881075147621) (268293651158261199661957120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (-696410962445 : Int) * (13414682557913059983097856 : Int) = (-9725699302481241468640625 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082E2AtanValue.lo) = N3.frac (-9725699302481241468640625) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (268293651158261199661957120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (268293651158261199661957120000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((146414313018864183881075147621 : Int) * 13414682557913059983097856 + (-9725699302481241468640625 : Int) * 268293651158261199661957120000) * (268293651158261199661957120000 : Int) = (-48099673030760645491737352379 : Int) * 268293651158261199661957120000 * 13414682557913059983097856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082E2AtanValue.lo)) = N3.frac (-48099673030760645491737352379) (268293651158261199661957120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((385639723471 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-713871904305 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.lo) - (1 : Rat)) = N3.frac (-713871904305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (858539683706435838918262784000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3281581743416289559 : Int) * (-713871904305 : Int) * (858539683706435838918262784000 : Int) = (468525801661021704768123730299 : Int) * 3904186467964045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.lo) - (1 : Rat))) = N3.frac (468525801661021704768123730299) (858539683706435838918262784000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (-696410962443 : Int) * (13414682557913059983097856 : Int) = (-9725699302453310549034375 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082E2AtanValue.hi) = N3.frac (-9725699302453310549034375) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (858539683706435838918262784000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (858539683706435838918262784000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((468525801661021704768123730299 : Int) * 13414682557913059983097856 + (-9725699302453310549034375 : Int) * 858539683706435838918262784000) * (858539683706435838918262784000 : Int) = (-153918953695990170370076269701 : Int) * 858539683706435838918262784000 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082E2AtanValue.hi)) = N3.frac (-153918953695990170370076269701) (858539683706435838918262784000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (268293651158261199661957120000 : Nat) := by decide +kernel
  have hInt79 : (-197120392381 : Int) * 268293651158261199661957120000 ≤ (-48099673030760645491737352379 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-48099673030760645491737352379 : Int) * 1099511627776 < ((-197120392381 : Int)+1) * 268293651158261199661957120000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082E2AtanValue.lo))) = N3.frac (-197120392381) 1099511627776 := root129_rdn_cert (-197120392381 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (858539683706435838918262784000 : Nat) := by decide +kernel
  have hInt83 : ((-197120392377 : Int)-1) * 858539683706435838918262784000 < (-153918953695990170370076269701 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-153918953695990170370076269701 : Int) * 1099511627776 ≤ (-197120392377 : Int) * 858539683706435838918262784000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082E2AtanValue.hi))) = N3.frac (-197120392377) 1099511627776 := root129_rup_cert (-197120392377 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082E2.g.lo = N3.frac (-197120392381) (1099511627776) := by simp only [q11EdgeS005G007082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-197120392381 : Int) * 1099511627776 = (-197120392381 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082E2AtanValue.lo))) = q11EdgeS005G007082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082E2.g.hi = N3.frac (-197120392377) (1099511627776) := by simp only [q11EdgeS005G007082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-197120392377 : Int) * 1099511627776 = (-197120392377 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082E2AtanValue.hi))) = q11EdgeS005G007082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082E2.l.lo = N3.frac (385639723471) (1099511627776) := by simp only [q11EdgeS005G007082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (385639723471 : Int) * 1099511627776 = (385639723471 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.lo) = q11EdgeS005G007082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082E2.l.hi = N3.frac (24102482717) (68719476736) := by simp only [q11EdgeS005G007082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (24102482717 : Int) * 68719476736 = (24102482717 : Int) * 68719476736 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E2LogValue.hi) = q11EdgeS005G007082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082E2.a.lo = N3.frac (-696410962445) (1099511627776) := by simp only [q11EdgeS005G007082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-696410962445 : Int) * 1099511627776 = (-696410962445 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082E2AtanValue.lo = q11EdgeS005G007082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082E2.a.hi = N3.frac (-696410962443) (1099511627776) := by simp only [q11EdgeS005G007082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-696410962443 : Int) * 1099511627776 = (-696410962443 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082E2AtanValue.hi = q11EdgeS005G007082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082E2_exact : edge (q11EdgeS005G007082X - 2) q11EdgeS005G007082Y = q11EdgeS005G007082E2 := by
  rw [q11EdgeS005G007082E2U_exact]
  exact q11EdgeS005G007082E2AtU_exact

end Li2Lean.P0.Q11Data
end
