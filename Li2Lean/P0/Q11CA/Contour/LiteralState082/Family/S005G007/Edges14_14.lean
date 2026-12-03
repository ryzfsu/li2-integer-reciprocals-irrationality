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

def q11EdgeS005G007082E0U : Rat := ((4526791192511800441 : Rat) / 3904186467964045000)
def q11EdgeS005G007082E0LogArgument : Rat := ((40463327013902905090022971035407794481 : Rat) / 15242671976633564975087412762025000000)
def q11EdgeS005G007082E0AtanArgument : Rat := ((4526791192511800441 : Rat) / 4468947137000000000)
theorem q11EdgeS005G007082E0U_exact : q11EdgeS005G007082X = q11EdgeS005G007082E0U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E0U = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4526791192511800441 : Int) * 3904186467964045000 = (4526791192511800441 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082X = q11EdgeS005G007082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G007082E0LogArgument_exact : q11EdgeS005G007082E0U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082E0LogArgument := by
  have hBridge1 : q11EdgeS005G007082E0U = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4526791192511800441 : Int) * (4526791192511800441 : Int) * (15242671976633564975087412762025000000 : Int) = (20491838500602408321022971035407794481 : Int) * 3904186467964045000 * 3904186467964045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E0U * q11EdgeS005G007082E0U) = N3.frac (20491838500602408321022971035407794481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0U ^ 2) = (q11EdgeS005G007082E0U * q11EdgeS005G007082E0U) := pow_two q11EdgeS005G007082E0U
  have hBridge8 : (q11EdgeS005G007082E0U ^ 2) = N3.frac (20491838500602408321022971035407794481) (15242671976633564975087412762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((20491838500602408321022971035407794481 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 15242671976633564975087412762025000000) * (15242671976633564975087412762025000000 : Int) = (40463327013902905090022971035407794481 : Int) * 15242671976633564975087412762025000000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082E0U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (40463327013902905090022971035407794481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082E0LogArgument = N3.frac (40463327013902905090022971035407794481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40463327013902905090022971035407794481 : Int) * 15242671976633564975087412762025000000 = (40463327013902905090022971035407794481 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082E0U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082E0AtanArgument_exact : q11EdgeS005G007082E0U / q11EdgeS005G007082Y = q11EdgeS005G007082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G007082E0U = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4526791192511800441 : Int) * 780837293592809 * (4468947137000000000 : Int) = (4526791192511800441 : Int) * 3904186467964045000 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E0U / q11EdgeS005G007082Y) = N3.frac (4526791192511800441) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082E0AtanArgument = N3.frac (4526791192511800441) (4468947137000000000) := by simp only [q11EdgeS005G007082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4526791192511800441 : Int) * 4468947137000000000 = (4526791192511800441 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082E0U / q11EdgeS005G007082Y) = q11EdgeS005G007082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082E0LogK : Int := 1
def q11EdgeS005G007082E0LogDown : Rat := ((364846617923 : Rat) / 274877906944)
def q11EdgeS005G007082E0LogUp : Rat := ((1459386471693 : Rat) / 1099511627776)
def q11EdgeS005G007082E0LogY : Rat := ((89968710979 : Rat) / 639724524867)
theorem q11EdgeS005G007082E0LogK_exact : logRed q11EdgeS005G007082E0LogArgument = q11EdgeS005G007082E0LogK := by
  have hBridge1 : q11EdgeS005G007082E0LogArgument = N3.frac (40463327013902905090022971035407794481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15242671976633564975087412762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-7070645639826915057533451980454356079 : Int) * 40463327013902905090022971035407794481 + (18769796211735476971640252474326789297 : Int) * 15242671976633564975087412762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082E0LogArgument.num = (40463327013902905090022971035407794481 : Int) ∧ q11EdgeS005G007082E0LogArgument.den = (15242671976633564975087412762025000000 : Nat) := N3.canonical hInt2 (-7070645639826915057533451980454356079) (18769796211735476971640252474326789297) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 40463327013902905090022971035407794481 := by decide +kernel
  have hInt6 : (40463327013902905090022971035407794481 : Nat) < 2 ^ (124 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 40463327013902905090022971035407794481 = 124 := N3.log2 hInt5 hInt6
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
  have hInt21 : (40463327013902905090022971035407794481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (40463327013902905090022971035407794481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082E0LogArgument / pow2z (1 : Int)) = N3.frac (40463327013902905090022971035407794481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (40463327013902905090022971035407794481 : Int) * 3 ≤ (4 : Int) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082E0LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (30485343953267129950174825524050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 30485343953267129950174825524050000000 ≤ (40463327013902905090022971035407794481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082E0LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 123 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082E0LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40463327013902905090022971035407794481 : Int) - (Nat.log2 15242671976633564975087412762025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082E0LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G007082E0LogDown_exact : rdn (q11EdgeS005G007082E0LogArgument / pow2z q11EdgeS005G007082E0LogK) = q11EdgeS005G007082E0LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G007082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E0LogArgument = N3.frac (40463327013902905090022971035407794481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40463327013902905090022971035407794481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (40463327013902905090022971035407794481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E0LogArgument / pow2z q11EdgeS005G007082E0LogK) = N3.frac (40463327013902905090022971035407794481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30485343953267129950174825524050000000 : Nat) := by decide +kernel
  have hInt17 : (1459386471692 : Int) * 30485343953267129950174825524050000000 ≤ (40463327013902905090022971035407794481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (40463327013902905090022971035407794481 : Int) * 1099511627776 < ((1459386471692 : Int)+1) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082E0LogArgument / pow2z q11EdgeS005G007082E0LogK)) = N3.frac (1459386471692) 1099511627776 := root129_rdn_cert (1459386471692 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082E0LogDown = N3.frac (364846617923) (274877906944) := by simp only [q11EdgeS005G007082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1459386471692 : Int) * 274877906944 = (364846617923 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082E0LogArgument / pow2z q11EdgeS005G007082E0LogK)) = q11EdgeS005G007082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082E0LogUp_exact : rup (q11EdgeS005G007082E0LogArgument / pow2z q11EdgeS005G007082E0LogK) = q11EdgeS005G007082E0LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G007082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E0LogArgument = N3.frac (40463327013902905090022971035407794481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30485343953267129950174825524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40463327013902905090022971035407794481 : Int) * 1 * (30485343953267129950174825524050000000 : Int) = (40463327013902905090022971035407794481 : Int) * 15242671976633564975087412762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E0LogArgument / pow2z q11EdgeS005G007082E0LogK) = N3.frac (40463327013902905090022971035407794481) (30485343953267129950174825524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30485343953267129950174825524050000000 : Nat) := by decide +kernel
  have hInt17 : ((1459386471693 : Int)-1) * 30485343953267129950174825524050000000 < (40463327013902905090022971035407794481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (40463327013902905090022971035407794481 : Int) * 1099511627776 ≤ (1459386471693 : Int) * 30485343953267129950174825524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082E0LogArgument / pow2z q11EdgeS005G007082E0LogK)) = N3.frac (1459386471693) 1099511627776 := root129_rup_cert (1459386471693 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082E0LogUp = N3.frac (1459386471693) (1099511627776) := by simp only [q11EdgeS005G007082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1459386471693 : Int) * 1099511627776 = (1459386471693 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082E0LogArgument / pow2z q11EdgeS005G007082E0LogK)) = q11EdgeS005G007082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082E0LogY_exact : logCoordinate q11EdgeS005G007082E0LogDown = q11EdgeS005G007082E0LogY := by
  have hBridge1 : q11EdgeS005G007082E0LogDown = N3.frac (364846617923) (274877906944) := by simp only [q11EdgeS005G007082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((364846617923 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (89968710979 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082E0LogDown - (1 : Rat)) = N3.frac (89968710979) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((364846617923 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (639724524867 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082E0LogDown + (1 : Rat)) = N3.frac (639724524867) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (89968710979 : Int) * 274877906944 * (639724524867 : Int) = (89968710979 : Int) * 274877906944 * (639724524867 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082E0LogDown - (1 : Rat)) / (q11EdgeS005G007082E0LogDown + (1 : Rat))) = N3.frac (89968710979) (639724524867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082E0LogDown = ((q11EdgeS005G007082E0LogDown - (1 : Rat)) / (q11EdgeS005G007082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082E0LogDown = N3.frac (89968710979) (639724524867) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (89968710979 : Int) * 639724524867 = (89968710979 : Int) * 639724524867 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082E0LogDown = q11EdgeS005G007082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082E0LogH0 : Rat := ((635595466373413744785289408054213035208149283136732789915879043291514122742415626740646330519151924479783125626821896884 : Rat) / 631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695)
def q11EdgeS005G007082E0LogH1 : Rat := ((520453619009395360726920727890864034151924799679942530666890763175594179147923273953687607906429 : Rat) / 1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255)
def q11EdgeS005G007082E0LogH2 : Rat := ((764782364143809120852967004505576167817142545290171568191163738110228384 : Rat) / 3769820675396745347656146225427555994894546526601141734574819756149707295)
def q11EdgeS005G007082E0LogH3 : Rat := ((1871118153129346817344430891792491484689630017895 : Rat) / 12896228717080269827547632117390593826377536455517)
def q11EdgeS005G007082E0LogH4 : Rat := ((508285718386267047921172 : Rat) / 4501722144879397915044579)
def q11EdgeS005G007082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082E0LogP1 : Rat := ((8094368955222835138441 : Rat) / 409247467716308901367689)
def q11EdgeS005G007082E0LogP2 : Rat := ((65518808783275211678409570497234019635910481 : Rat) / 167483489832211296461657559966111608134773200721)
def q11EdgeS005G007082E0LogP3 : Rat := ((530333411798524089456482409767456938523224692538660379448717900121 : Rat) / 68542194098122642684657204098682836270809936847293486083178541020903769)
def q11EdgeS005G007082E0LogP4 : Rat := ((4292714304379381023754206019398800938707146055286681513153824230691349788088417845651361 : Rat) / 28050719366376424725799167691095076575943813407732222613682605931705371423907954368582954919841)
def q11EdgeS005G007082E0LogP5 : Rat := ((34746813399009449887096203137109938890384748205329436111830553707361927696723405456078196835282130998255068201 : Rat) / 11479685868310376759451933029038907931403430729231263949903664110279586463886812919373286912723214492540747916262417449)
def q11EdgeS005G007082E0LogP6 : Rat := ((281253527669862929891891626309254632021820805615986488501346653339322768690626269304748964832777089555230724951871765606999731814641 : Rat) / 4698032371784718430996962821079940146035646811145919500381560727347456327336806897682222914485184715891884661007344299463639014079025558405361)
theorem q11EdgeS005G007082E0LogH6_exact : hsum (q11EdgeS005G007082E0LogY ^ 2) 6 0 = q11EdgeS005G007082E0LogH6 := by
  have hBridge1 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge8 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082E0LogH5_exact : hsum (q11EdgeS005G007082E0LogY ^ 2) 5 1 = q11EdgeS005G007082E0LogH5 := by
  have hBridge1 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge8 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8094368955222835138441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 409247467716308901367689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH6)) = q11EdgeS005G007082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082E0LogY ^ 2) 5 0 q11EdgeS005G007082E0LogH6 q11EdgeS005G007082E0LogH5 q11EdgeS005G007082E0LogH6_exact hBridge32
theorem q11EdgeS005G007082E0LogH4_exact : hsum (q11EdgeS005G007082E0LogY ^ 2) 4 2 = q11EdgeS005G007082E0LogH4 := by
  have hBridge1 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge8 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E0LogH4 = N3.frac (508285718386267047921172) (4501722144879397915044579) := by simp only [q11EdgeS005G007082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4501722144879397915044579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8094368955222835138441 : Int) * (1 : Int) * (4501722144879397915044579 : Int) = (8094368955222835138441 : Int) * 409247467716308901367689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH5) = N3.frac (8094368955222835138441) (4501722144879397915044579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4501722144879397915044579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4501722144879397915044579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4501722144879397915044579 + (8094368955222835138441 : Int) * 9) * (4501722144879397915044579 : Int) = (508285718386267047921172 : Int) * 9 * 4501722144879397915044579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH5)) = N3.frac (508285718386267047921172) (4501722144879397915044579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4501722144879397915044579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4501722144879397915044579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (508285718386267047921172 : Int) * 4501722144879397915044579 = (508285718386267047921172 : Int) * 4501722144879397915044579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH5)) = q11EdgeS005G007082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082E0LogY ^ 2) 4 1 q11EdgeS005G007082E0LogH5 q11EdgeS005G007082E0LogH4 q11EdgeS005G007082E0LogH5_exact hBridge32
theorem q11EdgeS005G007082E0LogH3_exact : hsum (q11EdgeS005G007082E0LogY ^ 2) 3 3 = q11EdgeS005G007082E0LogH3 := by
  have hBridge1 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge8 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E0LogH3 = N3.frac (1871118153129346817344430891792491484689630017895) (12896228717080269827547632117390593826377536455517) := by simp only [q11EdgeS005G007082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082E0LogH4 = N3.frac (508285718386267047921172) (4501722144879397915044579) := by simp only [q11EdgeS005G007082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4501722144879397915044579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1842318388154324261078233159627227689482505207931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8094368955222835138441 : Int) * (508285718386267047921172 : Int) * (1842318388154324261078233159627227689482505207931 : Int) = (4114252139288936609456818880751970743874972852 : Int) * 409247467716308901367689 * 4501722144879397915044579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH4) = N3.frac (4114252139288936609456818880751970743874972852) (1842318388154324261078233159627227689482505207931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1842318388154324261078233159627227689482505207931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12896228717080269827547632117390593826377536455517 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1842318388154324261078233159627227689482505207931 + (4114252139288936609456818880751970743874972852 : Int) * 7) * (12896228717080269827547632117390593826377536455517 : Int) = (1871118153129346817344430891792491484689630017895 : Int) * 7 * 1842318388154324261078233159627227689482505207931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH4)) = N3.frac (1871118153129346817344430891792491484689630017895) (12896228717080269827547632117390593826377536455517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12896228717080269827547632117390593826377536455517 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12896228717080269827547632117390593826377536455517 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1871118153129346817344430891792491484689630017895 : Int) * 12896228717080269827547632117390593826377536455517 = (1871118153129346817344430891792491484689630017895 : Int) * 12896228717080269827547632117390593826377536455517 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH4)) = q11EdgeS005G007082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082E0LogY ^ 2) 3 2 q11EdgeS005G007082E0LogH4 q11EdgeS005G007082E0LogH3 q11EdgeS005G007082E0LogH4_exact hBridge32
theorem q11EdgeS005G007082E0LogH2_exact : hsum (q11EdgeS005G007082E0LogY ^ 2) 2 4 = q11EdgeS005G007082E0LogH2 := by
  have hBridge1 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge8 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E0LogH2 = N3.frac (764782364143809120852967004505576167817142545290171568191163738110228384) (3769820675396745347656146225427555994894546526601141734574819756149707295) := by simp only [q11EdgeS005G007082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082E0LogH3 = N3.frac (1871118153129346817344430891792491484689630017895) (12896228717080269827547632117390593826377536455517) := by simp only [q11EdgeS005G007082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12896228717080269827547632117390593826377536455517 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (753964135079349069531229245085511198978909305320228346914963951229941459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8094368955222835138441 : Int) * (1871118153129346817344430891792491484689630017895 : Int) * (753964135079349069531229245085511198978909305320228346914963951229941459 : Int) = (2163645812892010264347551884012993767646647993988644255239957376057385 : Int) * 409247467716308901367689 * 12896228717080269827547632117390593826377536455517 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH3) = N3.frac (2163645812892010264347551884012993767646647993988644255239957376057385) (753964135079349069531229245085511198978909305320228346914963951229941459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (753964135079349069531229245085511198978909305320228346914963951229941459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3769820675396745347656146225427555994894546526601141734574819756149707295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 753964135079349069531229245085511198978909305320228346914963951229941459 + (2163645812892010264347551884012993767646647993988644255239957376057385 : Int) * 5) * (3769820675396745347656146225427555994894546526601141734574819756149707295 : Int) = (764782364143809120852967004505576167817142545290171568191163738110228384 : Int) * 5 * 753964135079349069531229245085511198978909305320228346914963951229941459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH3)) = N3.frac (764782364143809120852967004505576167817142545290171568191163738110228384) (3769820675396745347656146225427555994894546526601141734574819756149707295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3769820675396745347656146225427555994894546526601141734574819756149707295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3769820675396745347656146225427555994894546526601141734574819756149707295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (764782364143809120852967004505576167817142545290171568191163738110228384 : Int) * 3769820675396745347656146225427555994894546526601141734574819756149707295 = (764782364143809120852967004505576167817142545290171568191163738110228384 : Int) * 3769820675396745347656146225427555994894546526601141734574819756149707295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH3)) = q11EdgeS005G007082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082E0LogY ^ 2) 2 3 q11EdgeS005G007082E0LogH3 q11EdgeS005G007082E0LogH2 q11EdgeS005G007082E0LogH3_exact hBridge32
theorem q11EdgeS005G007082E0LogH1_exact : hsum (q11EdgeS005G007082E0LogY ^ 2) 1 5 = q11EdgeS005G007082E0LogH1 := by
  have hBridge1 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge8 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E0LogH1 = N3.frac (520453619009395360726920727890864034151924799679942530666890763175594179147923273953687607906429) (1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255) := by simp only [q11EdgeS005G007082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082E0LogH2 = N3.frac (764782364143809120852967004505576167817142545290171568191163738110228384) (3769820675396745347656146225427555994894546526601141734574819756149707295) := by simp only [q11EdgeS005G007082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3769820675396745347656146225427555994894546526601141734574819756149707295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8094368955222835138441 : Int) * (764782364143809120852967004505576167817142545290171568191163738110228384 : Int) * (1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 : Int) = (6190430625827574087269320220787630259621553871518449416042987760995703042944110529666767709344 : Int) * 409247467716308901367689 * 3769820675396745347656146225427555994894546526601141734574819756149707295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH2) = N3.frac (6190430625827574087269320220787630259621553871518449416042987760995703042944110529666767709344) (1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 + (6190430625827574087269320220787630259621553871518449416042987760995703042944110529666767709344 : Int) * 3) * (1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 : Int) = (520453619009395360726920727890864034151924799679942530666890763175594179147923273953687607906429 : Int) * 3 * 1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH2)) = N3.frac (520453619009395360726920727890864034151924799679942530666890763175594179147923273953687607906429) (1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (520453619009395360726920727890864034151924799679942530666890763175594179147923273953687607906429 : Int) * 1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 = (520453619009395360726920727890864034151924799679942530666890763175594179147923273953687607906429 : Int) * 1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH2)) = q11EdgeS005G007082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082E0LogY ^ 2) 1 4 q11EdgeS005G007082E0LogH2 q11EdgeS005G007082E0LogH1 q11EdgeS005G007082E0LogH2_exact hBridge32
theorem q11EdgeS005G007082E0LogH0_exact : hsum (q11EdgeS005G007082E0LogY ^ 2) 0 6 = q11EdgeS005G007082E0LogH0 := by
  have hBridge1 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge8 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082E0LogH0 = N3.frac (635595466373413744785289408054213035208149283136732789915879043291514122742415626740646330519151924479783125626821896884) (631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695) := by simp only [q11EdgeS005G007082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082E0LogH1 = N3.frac (520453619009395360726920727890864034151924799679942530666890763175594179147923273953687607906429) (1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255) := by simp only [q11EdgeS005G007082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8094368955222835138441 : Int) * (520453619009395360726920727890864034151924799679942530666890763175594179147923273953687607906429 : Int) * (631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 : Int) = (4212743616343023015433091457073098980960593029013272671177517226136867228640916175115550319375127390041990232388937189 : Int) * 409247467716308901367689 * 1542789565150703359918954223010229211676909737425272243752543326243795428314937490272062520591255 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH1) = N3.frac (4212743616343023015433091457073098980960593029013272671177517226136867228640916175115550319375127390041990232388937189) (631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 + (4212743616343023015433091457073098980960593029013272671177517226136867228640916175115550319375127390041990232388937189 : Int) * 1) * (631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 : Int) = (635595466373413744785289408054213035208149283136732789915879043291514122742415626740646330519151924479783125626821896884 : Int) * 1 * 631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH1)) = N3.frac (635595466373413744785289408054213035208149283136732789915879043291514122742415626740646330519151924479783125626821896884) (631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (635595466373413744785289408054213035208149283136732789915879043291514122742415626740646330519151924479783125626821896884 : Int) * 631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 = (635595466373413744785289408054213035208149283136732789915879043291514122742415626740646330519151924479783125626821896884 : Int) * 631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082E0LogY ^ 2) * q11EdgeS005G007082E0LogH1)) = q11EdgeS005G007082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082E0LogY ^ 2) 0 5 q11EdgeS005G007082E0LogH1 q11EdgeS005G007082E0LogH0 q11EdgeS005G007082E0LogH1_exact hBridge32
theorem q11EdgeS005G007082E0LogP0_exact : (q11EdgeS005G007082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082E0LogP0 := by
  have hBridge1 : q11EdgeS005G007082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082E0LogP1_exact : (q11EdgeS005G007082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082E0LogP1 := by
  have hBridge1 : q11EdgeS005G007082E0LogP1 = N3.frac (8094368955222835138441) (409247467716308901367689) := by simp only [q11EdgeS005G007082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge10 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8094368955222835138441 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 1 * 409247467716308901367689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E0LogP0 * (q11EdgeS005G007082E0LogY ^ 2)) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8094368955222835138441 : Int) * 409247467716308901367689 = (8094368955222835138441 : Int) * 409247467716308901367689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082E0LogP0 * (q11EdgeS005G007082E0LogY ^ 2)) = q11EdgeS005G007082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E0LogY ^ 2) 0 q11EdgeS005G007082E0LogP0 q11EdgeS005G007082E0LogP1 q11EdgeS005G007082E0LogP0_exact hBridge19
theorem q11EdgeS005G007082E0LogP2_exact : (q11EdgeS005G007082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082E0LogP2 := by
  have hBridge1 : q11EdgeS005G007082E0LogP2 = N3.frac (65518808783275211678409570497234019635910481) (167483489832211296461657559966111608134773200721) := by simp only [q11EdgeS005G007082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E0LogP1 = N3.frac (8094368955222835138441) (409247467716308901367689) := by simp only [q11EdgeS005G007082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge10 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge9.trans hBridge8
  have hInt11 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (167483489832211296461657559966111608134773200721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8094368955222835138441 : Int) * (8094368955222835138441 : Int) * (167483489832211296461657559966111608134773200721 : Int) = (65518808783275211678409570497234019635910481 : Int) * 409247467716308901367689 * 409247467716308901367689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E0LogP1 * (q11EdgeS005G007082E0LogY ^ 2)) = N3.frac (65518808783275211678409570497234019635910481) (167483489832211296461657559966111608134773200721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167483489832211296461657559966111608134773200721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (167483489832211296461657559966111608134773200721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (65518808783275211678409570497234019635910481 : Int) * 167483489832211296461657559966111608134773200721 = (65518808783275211678409570497234019635910481 : Int) * 167483489832211296461657559966111608134773200721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082E0LogP1 * (q11EdgeS005G007082E0LogY ^ 2)) = q11EdgeS005G007082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E0LogY ^ 2) 1 q11EdgeS005G007082E0LogP1 q11EdgeS005G007082E0LogP2 q11EdgeS005G007082E0LogP1_exact hBridge19
theorem q11EdgeS005G007082E0LogP3_exact : (q11EdgeS005G007082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082E0LogP3 := by
  have hBridge1 : q11EdgeS005G007082E0LogP3 = N3.frac (530333411798524089456482409767456938523224692538660379448717900121) (68542194098122642684657204098682836270809936847293486083178541020903769) := by simp only [q11EdgeS005G007082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E0LogP2 = N3.frac (65518808783275211678409570497234019635910481) (167483489832211296461657559966111608134773200721) := by simp only [q11EdgeS005G007082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge10 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge9.trans hBridge8
  have hInt11 : (167483489832211296461657559966111608134773200721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68542194098122642684657204098682836270809936847293486083178541020903769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65518808783275211678409570497234019635910481 : Int) * (8094368955222835138441 : Int) * (68542194098122642684657204098682836270809936847293486083178541020903769 : Int) = (530333411798524089456482409767456938523224692538660379448717900121 : Int) * 167483489832211296461657559966111608134773200721 * 409247467716308901367689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E0LogP2 * (q11EdgeS005G007082E0LogY ^ 2)) = N3.frac (530333411798524089456482409767456938523224692538660379448717900121) (68542194098122642684657204098682836270809936847293486083178541020903769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68542194098122642684657204098682836270809936847293486083178541020903769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68542194098122642684657204098682836270809936847293486083178541020903769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (530333411798524089456482409767456938523224692538660379448717900121 : Int) * 68542194098122642684657204098682836270809936847293486083178541020903769 = (530333411798524089456482409767456938523224692538660379448717900121 : Int) * 68542194098122642684657204098682836270809936847293486083178541020903769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082E0LogP2 * (q11EdgeS005G007082E0LogY ^ 2)) = q11EdgeS005G007082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E0LogY ^ 2) 2 q11EdgeS005G007082E0LogP2 q11EdgeS005G007082E0LogP3 q11EdgeS005G007082E0LogP2_exact hBridge19
theorem q11EdgeS005G007082E0LogP4_exact : (q11EdgeS005G007082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082E0LogP4 := by
  have hBridge1 : q11EdgeS005G007082E0LogP4 = N3.frac (4292714304379381023754206019398800938707146055286681513153824230691349788088417845651361) (28050719366376424725799167691095076575943813407732222613682605931705371423907954368582954919841) := by simp only [q11EdgeS005G007082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E0LogP3 = N3.frac (530333411798524089456482409767456938523224692538660379448717900121) (68542194098122642684657204098682836270809936847293486083178541020903769) := by simp only [q11EdgeS005G007082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge10 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge9.trans hBridge8
  have hInt11 : (68542194098122642684657204098682836270809936847293486083178541020903769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (28050719366376424725799167691095076575943813407732222613682605931705371423907954368582954919841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (530333411798524089456482409767456938523224692538660379448717900121 : Int) * (8094368955222835138441 : Int) * (28050719366376424725799167691095076575943813407732222613682605931705371423907954368582954919841 : Int) = (4292714304379381023754206019398800938707146055286681513153824230691349788088417845651361 : Int) * 68542194098122642684657204098682836270809936847293486083178541020903769 * 409247467716308901367689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E0LogP3 * (q11EdgeS005G007082E0LogY ^ 2)) = N3.frac (4292714304379381023754206019398800938707146055286681513153824230691349788088417845651361) (28050719366376424725799167691095076575943813407732222613682605931705371423907954368582954919841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28050719366376424725799167691095076575943813407732222613682605931705371423907954368582954919841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (28050719366376424725799167691095076575943813407732222613682605931705371423907954368582954919841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4292714304379381023754206019398800938707146055286681513153824230691349788088417845651361 : Int) * 28050719366376424725799167691095076575943813407732222613682605931705371423907954368582954919841 = (4292714304379381023754206019398800938707146055286681513153824230691349788088417845651361 : Int) * 28050719366376424725799167691095076575943813407732222613682605931705371423907954368582954919841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082E0LogP3 * (q11EdgeS005G007082E0LogY ^ 2)) = q11EdgeS005G007082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E0LogY ^ 2) 3 q11EdgeS005G007082E0LogP3 q11EdgeS005G007082E0LogP4 q11EdgeS005G007082E0LogP3_exact hBridge19
theorem q11EdgeS005G007082E0LogP5_exact : (q11EdgeS005G007082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082E0LogP5 := by
  have hBridge1 : q11EdgeS005G007082E0LogP5 = N3.frac (34746813399009449887096203137109938890384748205329436111830553707361927696723405456078196835282130998255068201) (11479685868310376759451933029038907931403430729231263949903664110279586463886812919373286912723214492540747916262417449) := by simp only [q11EdgeS005G007082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E0LogP4 = N3.frac (4292714304379381023754206019398800938707146055286681513153824230691349788088417845651361) (28050719366376424725799167691095076575943813407732222613682605931705371423907954368582954919841) := by simp only [q11EdgeS005G007082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge10 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge9.trans hBridge8
  have hInt11 : (28050719366376424725799167691095076575943813407732222613682605931705371423907954368582954919841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11479685868310376759451933029038907931403430729231263949903664110279586463886812919373286912723214492540747916262417449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4292714304379381023754206019398800938707146055286681513153824230691349788088417845651361 : Int) * (8094368955222835138441 : Int) * (11479685868310376759451933029038907931403430729231263949903664110279586463886812919373286912723214492540747916262417449 : Int) = (34746813399009449887096203137109938890384748205329436111830553707361927696723405456078196835282130998255068201 : Int) * 28050719366376424725799167691095076575943813407732222613682605931705371423907954368582954919841 * 409247467716308901367689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E0LogP4 * (q11EdgeS005G007082E0LogY ^ 2)) = N3.frac (34746813399009449887096203137109938890384748205329436111830553707361927696723405456078196835282130998255068201) (11479685868310376759451933029038907931403430729231263949903664110279586463886812919373286912723214492540747916262417449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11479685868310376759451933029038907931403430729231263949903664110279586463886812919373286912723214492540747916262417449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11479685868310376759451933029038907931403430729231263949903664110279586463886812919373286912723214492540747916262417449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34746813399009449887096203137109938890384748205329436111830553707361927696723405456078196835282130998255068201 : Int) * 11479685868310376759451933029038907931403430729231263949903664110279586463886812919373286912723214492540747916262417449 = (34746813399009449887096203137109938890384748205329436111830553707361927696723405456078196835282130998255068201 : Int) * 11479685868310376759451933029038907931403430729231263949903664110279586463886812919373286912723214492540747916262417449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082E0LogP4 * (q11EdgeS005G007082E0LogY ^ 2)) = q11EdgeS005G007082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E0LogY ^ 2) 4 q11EdgeS005G007082E0LogP4 q11EdgeS005G007082E0LogP5 q11EdgeS005G007082E0LogP4_exact hBridge19
theorem q11EdgeS005G007082E0LogP6_exact : (q11EdgeS005G007082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082E0LogP6 := by
  have hBridge1 : q11EdgeS005G007082E0LogP6 = N3.frac (281253527669862929891891626309254632021820805615986488501346653339322768690626269304748964832777089555230724951871765606999731814641) (4698032371784718430996962821079940146035646811145919500381560727347456327336806897682222914485184715891884661007344299463639014079025558405361) := by simp only [q11EdgeS005G007082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082E0LogP5 = N3.frac (34746813399009449887096203137109938890384748205329436111830553707361927696723405456078196835282130998255068201) (11479685868310376759451933029038907931403430729231263949903664110279586463886812919373286912723214492540747916262417449) := by simp only [q11EdgeS005G007082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge10 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge9.trans hBridge8
  have hInt11 : (11479685868310376759451933029038907931403430729231263949903664110279586463886812919373286912723214492540747916262417449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4698032371784718430996962821079940146035646811145919500381560727347456327336806897682222914485184715891884661007344299463639014079025558405361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34746813399009449887096203137109938890384748205329436111830553707361927696723405456078196835282130998255068201 : Int) * (8094368955222835138441 : Int) * (4698032371784718430996962821079940146035646811145919500381560727347456327336806897682222914485184715891884661007344299463639014079025558405361 : Int) = (281253527669862929891891626309254632021820805615986488501346653339322768690626269304748964832777089555230724951871765606999731814641 : Int) * 11479685868310376759451933029038907931403430729231263949903664110279586463886812919373286912723214492540747916262417449 * 409247467716308901367689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082E0LogP5 * (q11EdgeS005G007082E0LogY ^ 2)) = N3.frac (281253527669862929891891626309254632021820805615986488501346653339322768690626269304748964832777089555230724951871765606999731814641) (4698032371784718430996962821079940146035646811145919500381560727347456327336806897682222914485184715891884661007344299463639014079025558405361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4698032371784718430996962821079940146035646811145919500381560727347456327336806897682222914485184715891884661007344299463639014079025558405361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4698032371784718430996962821079940146035646811145919500381560727347456327336806897682222914485184715891884661007344299463639014079025558405361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (281253527669862929891891626309254632021820805615986488501346653339322768690626269304748964832777089555230724951871765606999731814641 : Int) * 4698032371784718430996962821079940146035646811145919500381560727347456327336806897682222914485184715891884661007344299463639014079025558405361 = (281253527669862929891891626309254632021820805615986488501346653339322768690626269304748964832777089555230724951871765606999731814641 : Int) * 4698032371784718430996962821079940146035646811145919500381560727347456327336806897682222914485184715891884661007344299463639014079025558405361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082E0LogP5 * (q11EdgeS005G007082E0LogY ^ 2)) = q11EdgeS005G007082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E0LogY ^ 2) 5 q11EdgeS005G007082E0LogP5 q11EdgeS005G007082E0LogP6 q11EdgeS005G007082E0LogP5_exact hBridge19
def q11EdgeS005G007082E0LogPositive : QI := ⟨((134181264979 : Rat) / 137438953472), ((1073450119871 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082E0LogPositive_exact : logPos q11EdgeS005G007082E0LogArgument q11EdgeS005G007082E0LogK = q11EdgeS005G007082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082E0LogArgument q11EdgeS005G007082E0LogK q11EdgeS005G007082E0LogDown q11EdgeS005G007082E0LogUp q11EdgeS005G007082E0LogY q11EdgeS005G007082E0LogH0 q11EdgeS005G007082E0LogP6 q11EdgeS005G007082E0LogPositive
    q11EdgeS005G007082E0LogDown_exact q11EdgeS005G007082E0LogUp_exact q11EdgeS005G007082E0LogY_exact q11EdgeS005G007082E0LogH0_exact q11EdgeS005G007082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082E0LogDown = N3.frac (364846617923) (274877906944) := by simp only [q11EdgeS005G007082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082E0LogUp = N3.frac (1459386471693) (1099511627776) := by simp only [q11EdgeS005G007082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082E0LogY = N3.frac (89968710979) (639724524867) := by simp only [q11EdgeS005G007082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082E0LogH0 = N3.frac (635595466373413744785289408054213035208149283136732789915879043291514122742415626740646330519151924479783125626821896884) (631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695) := by simp only [q11EdgeS005G007082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082E0LogP6 = N3.frac (281253527669862929891891626309254632021820805615986488501346653339322768690626269304748964832777089555230724951871765606999731814641) (4698032371784718430996962821079940146035646811145919500381560727347456327336806897682222914485184715891884661007344299463639014079025558405361) := by simp only [q11EdgeS005G007082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (364846617923 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (639724524867 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 639724524867 ≤ (89968710979 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G007082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (89968710979 : Int) * (635595466373413744785289408054213035208149283136732789915879043291514122742415626740646330519151924479783125626821896884 : Int) * (403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565 : Int) = (57183704813712374494173771164099487327936333960014750914294047368617262952309122386522353502134486517713242958120787451065136689436 : Int) * 639724524867 * 631382722757070721769856316597139936227188690107719517244701526065377255513774710565530780199776797089741135394432959695 := by decide +kernel
  have hBridge21 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogH0) = N3.frac (57183704813712374494173771164099487327936333960014750914294047368617262952309122386522353502134486517713242958120787451065136689436) (403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (57183704813712374494173771164099487327936333960014750914294047368617262952309122386522353502134486517713242958120787451065136689436 : Int) * (403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565 : Int) = (114367409627424748988347542328198974655872667920029501828588094737234525904618244773044707004268973035426485916241574902130273378872 : Int) * 1 * 403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogH0)) = N3.frac (114367409627424748988347542328198974655872667920029501828588094737234525904618244773044707004268973035426485916241574902130273378872) (403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4698032371784718430996962821079940146035646811145919500381560727347456327336806897682222914485184715891884661007344299463639014079025558405361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3005446526849764095080909765835428641747452749905347032187423961510258432226571616100688337521414764284666298904088693571857431224508948941218923910611987 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (89968710979 : Int) * (281253527669862929891891626309254632021820805615986488501346653339322768690626269304748964832777089555230724951871765606999731814641 : Int) * (3005446526849764095080909765835428641747452749905347032187423961510258432226571616100688337521414764284666298904088693571857431224508948941218923910611987 : Int) = (25304017342754077267989737443007602461288194481793628445946763906574435391921025089583978889189557036127352750855594564966591370961947329643539 : Int) * 639724524867 * 4698032371784718430996962821079940146035646811145919500381560727347456327336806897682222914485184715891884661007344299463639014079025558405361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogP6) = N3.frac (25304017342754077267989737443007602461288194481793628445946763906574435391921025089583978889189557036127352750855594564966591370961947329643539) (3005446526849764095080909765835428641747452749905347032187423961510258432226571616100688337521414764284666298904088693571857431224508948941218923910611987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (639724524867 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (89968710979 : Int) * (89968710979 : Int) * (409247467716308901367689 : Int) = (8094368955222835138441 : Int) * 639724524867 * 639724524867 := by decide +kernel
  have hBridge36 : (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) = N3.frac (8094368955222835138441) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G007082E0LogY ^ 2) = (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogY) := pow_two q11EdgeS005G007082E0LogY
  have hBridge38 : (q11EdgeS005G007082E0LogY ^ 2) = N3.frac (8094368955222835138441) (409247467716308901367689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 409247467716308901367689 - (8094368955222835138441 : Int) * 1) * (409247467716308901367689 : Int) = (401153098761086066229248 : Int) * 1 * 409247467716308901367689 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G007082E0LogY ^ 2)) = N3.frac (401153098761086066229248) (409247467716308901367689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3005446526849764095080909765835428641747452749905347032187423961510258432226571616100688337521414764284666298904088693571857431224508948941218923910611987 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (409247467716308901367689 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2946002803961834881097219429230170441937598149096092786696474381908156213746992328868228099117711838334434542308093572510856948540982209435234065589469184 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (401153098761086066229248 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (25304017342754077267989737443007602461288194481793628445946763906574435391921025089583978889189557036127352750855594564966591370961947329643539 : Int) * 409247467716308901367689 * (2946002803961834881097219429230170441937598149096092786696474381908156213746992328868228099117711838334434542308093572510856948540982209435234065589469184 : Int) = (25304017342754077267989737443007602461288194481793628445946763906574435391921025089583978889189557036127352750855594564966591370961947329643539 : Int) * 3005446526849764095080909765835428641747452749905347032187423961510258432226571616100688337521414764284666298904088693571857431224508948941218923910611987 * (401153098761086066229248 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogP6) / ((1 : Rat) - (q11EdgeS005G007082E0LogY ^ 2))) = N3.frac (25304017342754077267989737443007602461288194481793628445946763906574435391921025089583978889189557036127352750855594564966591370961947329643539) (2946002803961834881097219429230170441937598149096092786696474381908156213746992328868228099117711838334434542308093572510856948540982209435234065589469184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2946002803961834881097219429230170441937598149096092786696474381908156213746992328868228099117711838334434542308093572510856948540982209435234065589469184 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1473001401980917440548609714615085220968799074548046393348237190954078106873496164434114049558855919167217271154046786255428474270491104717617032794734592 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (25304017342754077267989737443007602461288194481793628445946763906574435391921025089583978889189557036127352750855594564966591370961947329643539 : Int) * (1473001401980917440548609714615085220968799074548046393348237190954078106873496164434114049558855919167217271154046786255428474270491104717617032794734592 : Int) = (25304017342754077267989737443007602461288194481793628445946763906574435391921025089583978889189557036127352750855594564966591370961947329643539 : Int) * 1 * 2946002803961834881097219429230170441937598149096092786696474381908156213746992328868228099117711838334434542308093572510856948540982209435234065589469184 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogP6) / ((1 : Rat) - (q11EdgeS005G007082E0LogY ^ 2)))) = N3.frac (25304017342754077267989737443007602461288194481793628445946763906574435391921025089583978889189557036127352750855594564966591370961947329643539) (1473001401980917440548609714615085220968799074548046393348237190954078106873496164434114049558855919167217271154046786255428474270491104717617032794734592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G007082E0LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082E0LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G007082E0LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G007082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1459386471693 : Int) * 274877906944 - (364846617923 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G007082E0LogUp - q11EdgeS005G007082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1459386471692 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (364846617923 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1459386471692 : Int) = (1 : Int) * 1099511627776 * (364846617923 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G007082E0LogUp - q11EdgeS005G007082E0LogDown) / q11EdgeS005G007082E0LogDown) = N3.frac (1) (1459386471692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1473001401980917440548609714615085220968799074548046393348237190954078106873496164434114049558855919167217271154046786255428474270491104717617032794734592 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (27005025702983486410057844767943229051094649700047517211384348500824765292680763014625424241912358518065649971157524414682855361625670253156312267903467520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((114367409627424748988347542328198974655872667920029501828588094737234525904618244773044707004268973035426485916241574902130273378872 : Int) * 1473001401980917440548609714615085220968799074548046393348237190954078106873496164434114049558855919167217271154046786255428474270491104717617032794734592 - (25304017342754077267989737443007602461288194481793628445946763906574435391921025089583978889189557036127352750855594564966591370961947329643539 : Int) * 403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565) * (27005025702983486410057844767943229051094649700047517211384348500824765292680763014625424241912358518065649971157524414682855361625670253156312267903467520 : Int) = (7646473461089410634835126974501843335385684038105023447171105594449304097112161014560068348022357059060269697881190635736107892434719807207327450475143161 : Int) * 403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565 * 1473001401980917440548609714615085220968799074548046393348237190954078106873496164434114049558855919167217271154046786255428474270491104717617032794734592 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogP6) / ((1 : Rat) - (q11EdgeS005G007082E0LogY ^ 2))))) = N3.frac (7646473461089410634835126974501843335385684038105023447171105594449304097112161014560068348022357059060269697881190635736107892434719807207327450475143161) (27005025702983486410057844767943229051094649700047517211384348500824765292680763014625424241912358518065649971157524414682855361625670253156312267903467520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G007082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (27005025702983486410057844767943229051094649700047517211384348500824765292680763014625424241912358518065649971157524414682855361625670253156312267903467520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2575399942682598725324425198358843712911095590595962258470949983675457505481792737448255943480716563993992802730324212520871673739020371738082148352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((7646473461089410634835126974501843335385684038105023447171105594449304097112161014560068348022357059060269697881190635736107892434719807207327450475143161 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 27005025702983486410057844767943229051094649700047517211384348500824765292680763014625424241912358518065649971157524414682855361625670253156312267903467520) * (2575399942682598725324425198358843712911095590595962258470949983675457505481792737448255943480716563993992802730324212520871673739020371738082148352000000000000000000000 : Int) = (2514355744176985673866860575695104730768217310379610328396793739172407135973071081152201874660075096750160434765874479005212480041576063364320254917665498583552715146409 : Int) * 27005025702983486410057844767943229051094649700047517211384348500824765292680763014625424241912358518065649971157524414682855361625670253156312267903467520 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogP6) / ((1 : Rat) - (q11EdgeS005G007082E0LogY ^ 2))))) + ((q11EdgeS005G007082E0LogK : Rat) * L2.lo)) = N3.frac (2514355744176985673866860575695104730768217310379610328396793739172407135973071081152201874660075096750160434765874479005212480041576063364320254917665498583552715146409) (2575399942682598725324425198358843712911095590595962258470949983675457505481792737448255943480716563993992802730324212520871673739020371738082148352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1473001401980917440548609714615085220968799074548046393348237190954078106873496164434114049558855919167217271154046786255428474270491104717617032794734592 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (81015077108950459230173534303829687153283949100142551634153045502474295878042289043876272725737075554196949913472573244048566084877010759468936803710402560 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((114367409627424748988347542328198974655872667920029501828588094737234525904618244773044707004268973035426485916241574902130273378872 : Int) * 1473001401980917440548609714615085220968799074548046393348237190954078106873496164434114049558855919167217271154046786255428474270491104717617032794734592 + (25304017342754077267989737443007602461288194481793628445946763906574435391921025089583978889189557036127352750855594564966591370961947329643539 : Int) * 403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565) * (81015077108950459230173534303829687153283949100142551634153045502474295878042289043876272725737075554196949913472573244048566084877010759468936803710402560 : Int) = (22939420386051673812208329422984401124887888385056771734510615912402056321059670936791517803921308854991660367617580709802439079450484472427796557686218773 : Int) * 403911012324999855748938085457964071954048965346316971218269296735403280762657982690214623230966022857685716200228741777768436235565 * 1473001401980917440548609714615085220968799074548046393348237190954078106873496164434114049558855919167217271154046786255428474270491104717617032794734592 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogP6) / ((1 : Rat) - (q11EdgeS005G007082E0LogY ^ 2))))) = N3.frac (22939420386051673812208329422984401124887888385056771734510615912402056321059670936791517803921308854991660367617580709802439079450484472427796557686218773) (81015077108950459230173534303829687153283949100142551634153045502474295878042289043876272725737075554196949913472573244048566084877010759468936803710402560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (81015077108950459230173534303829687153283949100142551634153045502474295878042289043876272725737075554196949913472573244048566084877010759468936803710402560 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1459386471692 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (81015077108950459230173534303829687153283949100142551634153045502474295878042289043876272725737075554196949913472573244048566084877010759468936803710402560 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((22939420386051673812208329422984401124887888385056771734510615912402056321059670936791517803921308854991660367617580709802439079450484472427796557686218773 : Int) * 1459386471692 + (1 : Int) * 81015077108950459230173534303829687153283949100142551634153045502474295878042289043876272725737075554196949913472573244048566084877010759468936803710402560) * (81015077108950459230173534303829687153283949100142551634153045502474295878042289043876272725737075554196949913472573244048566084877010759468936803710402560 : Int) = (22939420386107186919038093496701086138128554268953911930380858110975887998090054189791412907079318643983595117142731065428881314127436291099566574552850453 : Int) * 81015077108950459230173534303829687153283949100142551634153045502474295878042289043876272725737075554196949913472573244048566084877010759468936803710402560 * 1459386471692 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogP6) / ((1 : Rat) - (q11EdgeS005G007082E0LogY ^ 2))))) + ((q11EdgeS005G007082E0LogUp - q11EdgeS005G007082E0LogDown) / q11EdgeS005G007082E0LogDown)) = N3.frac (22939420386107186919038093496701086138128554268953911930380858110975887998090054189791412907079318643983595117142731065428881314127436291099566574552850453) (81015077108950459230173534303829687153283949100142551634153045502474295878042289043876272725737075554196949913472573244048566084877010759468936803710402560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G007082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (81015077108950459230173534303829687153283949100142551634153045502474295878042289043876272725737075554196949913472573244048566084877010759468936803710402560 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (7726199828047796175973275595076531138733286771787886775412849951026372516445378212344767830442149691981978408190972637562615021217061115214246445056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((22939420386107186919038093496701086138128554268953911930380858110975887998090054189791412907079318643983595117142731065428881314127436291099566574552850453 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 81015077108950459230173534303829687153283949100142551634153045502474295878042289043876272725737075554196949913472573244048566084877010759468936803710402560) * (7726199828047796175973275595076531138733286771787886775412849951026372516445378212344767830442149691981978408190972637562615021217061115214246445056000000000000000000000 : Int) = (7543067232801700869887565946665440629606447479477022139290878012859487324589795460826990046176641168150286592252420822591385367479230814864234643729083873371304520790533 : Int) * 81015077108950459230173534303829687153283949100142551634153045502474295878042289043876272725737075554196949913472573244048566084877010759468936803710402560 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogP6) / ((1 : Rat) - (q11EdgeS005G007082E0LogY ^ 2))))) + ((q11EdgeS005G007082E0LogUp - q11EdgeS005G007082E0LogDown) / q11EdgeS005G007082E0LogDown)) + ((q11EdgeS005G007082E0LogK : Rat) * L2.hi)) = N3.frac (7543067232801700869887565946665440629606447479477022139290878012859487324589795460826990046176641168150286592252420822591385367479230814864234643729083873371304520790533) (7726199828047796175973275595076531138733286771787886775412849951026372516445378212344767830442149691981978408190972637562615021217061115214246445056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2575399942682598725324425198358843712911095590595962258470949983675457505481792737448255943480716563993992802730324212520871673739020371738082148352000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1073450119832 : Int) * 2575399942682598725324425198358843712911095590595962258470949983675457505481792737448255943480716563993992802730324212520871673739020371738082148352000000000000000000000 ≤ (2514355744176985673866860575695104730768217310379610328396793739172407135973071081152201874660075096750160434765874479005212480041576063364320254917665498583552715146409 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2514355744176985673866860575695104730768217310379610328396793739172407135973071081152201874660075096750160434765874479005212480041576063364320254917665498583552715146409 : Int) * 1099511627776 < ((1073450119832 : Int)+1) * 2575399942682598725324425198358843712911095590595962258470949983675457505481792737448255943480716563993992802730324212520871673739020371738082148352000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogP6) / ((1 : Rat) - (q11EdgeS005G007082E0LogY ^ 2))))) + ((q11EdgeS005G007082E0LogK : Rat) * L2.lo))) = N3.frac (1073450119832) 1099511627776 := root129_rdn_cert (1073450119832 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7726199828047796175973275595076531138733286771787886775412849951026372516445378212344767830442149691981978408190972637562615021217061115214246445056000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1073450119871 : Int)-1) * 7726199828047796175973275595076531138733286771787886775412849951026372516445378212344767830442149691981978408190972637562615021217061115214246445056000000000000000000000 < (7543067232801700869887565946665440629606447479477022139290878012859487324589795460826990046176641168150286592252420822591385367479230814864234643729083873371304520790533 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (7543067232801700869887565946665440629606447479477022139290878012859487324589795460826990046176641168150286592252420822591385367479230814864234643729083873371304520790533 : Int) * 1099511627776 ≤ (1073450119871 : Int) * 7726199828047796175973275595076531138733286771787886775412849951026372516445378212344767830442149691981978408190972637562615021217061115214246445056000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogP6) / ((1 : Rat) - (q11EdgeS005G007082E0LogY ^ 2))))) + ((q11EdgeS005G007082E0LogUp - q11EdgeS005G007082E0LogDown) / q11EdgeS005G007082E0LogDown)) + ((q11EdgeS005G007082E0LogK : Rat) * L2.hi))) = N3.frac (1073450119871) 1099511627776 := root129_rup_cert (1073450119871 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G007082E0LogPositive.lo = N3.frac (134181264979) (137438953472) := by simp only [q11EdgeS005G007082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G007082E0LogPositive.hi = N3.frac (1073450119871) (1099511627776) := by simp only [q11EdgeS005G007082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1073450119832 : Int) * 137438953472 = (134181264979 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogP6) / ((1 : Rat) - (q11EdgeS005G007082E0LogY ^ 2))))) + ((q11EdgeS005G007082E0LogK : Rat) * L2.lo))) = q11EdgeS005G007082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1073450119871 : Int) * 1099511627776 = (1073450119871 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082E0LogY * q11EdgeS005G007082E0LogP6) / ((1 : Rat) - (q11EdgeS005G007082E0LogY ^ 2))))) + ((q11EdgeS005G007082E0LogUp - q11EdgeS005G007082E0LogDown) / q11EdgeS005G007082E0LogDown)) + ((q11EdgeS005G007082E0LogK : Rat) * L2.hi))) = q11EdgeS005G007082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G007082E0LogValue : QI := ⟨((134181264979 : Rat) / 137438953472), ((1073450119871 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082E0LogValue_exact : logI q11EdgeS005G007082E0LogArgument = q11EdgeS005G007082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082E0LogArgument q11EdgeS005G007082E0LogK q11EdgeS005G007082E0LogPositive q11EdgeS005G007082E0LogValue q11EdgeS005G007082E0LogK_exact q11EdgeS005G007082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082E0LogArgument = N3.frac (40463327013902905090022971035407794481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15242671976633564975087412762025000000 < (40463327013902905090022971035407794481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082E0LogPositive.lo = N3.frac (134181264979) (137438953472) := by simp only [q11EdgeS005G007082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082E0LogPositive.hi = N3.frac (1073450119871) (1099511627776) := by simp only [q11EdgeS005G007082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082E0LogValue.lo = N3.frac (134181264979) (137438953472) := by simp only [q11EdgeS005G007082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082E0LogValue.hi = N3.frac (1073450119871) (1099511627776) := by simp only [q11EdgeS005G007082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (134181264979 : Int) * 137438953472 = (134181264979 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082E0LogPositive.lo = q11EdgeS005G007082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1073450119871 : Int) * 1099511627776 = (1073450119871 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082E0LogPositive.hi = q11EdgeS005G007082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082E0AtanMagnitude : Rat := ((4526791192511800441 : Rat) / 4468947137000000000)
def q11EdgeS005G007082E0AtanReduced : Rat := ((4468947137000000000 : Rat) / 4526791192511800441)
def q11EdgeS005G007082E0AtanRatio : Rat := ((4295414970464598677 : Rat) / 31514006181047201764)
def q11EdgeS005G007082E0AtanDown : Rat := ((149865386171 : Rat) / 1099511627776)
def q11EdgeS005G007082E0AtanUp : Rat := ((37466346543 : Rat) / 274877906944)
def q11EdgeS005G007082E0AtanIndex : Nat := 3
theorem q11EdgeS005G007082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082E0AtanArgument = q11EdgeS005G007082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082E0AtanArgument = N3.frac (4526791192511800441) (4468947137000000000) := by simp only [q11EdgeS005G007082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4468947137000000000 ≤ (4526791192511800441 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082E0AtanMagnitude = N3.frac (4526791192511800441) (4468947137000000000) := by simp only [q11EdgeS005G007082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4526791192511800441 : Int) * 4468947137000000000 = (4526791192511800441 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082E0AtanArgument = q11EdgeS005G007082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082E0AtanMagnitude = q11EdgeS005G007082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G007082E0AtanMagnitude = N3.frac (4526791192511800441) (4468947137000000000) := by simp only [q11EdgeS005G007082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4468947137000000000 < (4526791192511800441 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G007082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4526791192511800441 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4526791192511800441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4468947137000000000 * (4526791192511800441 : Int) = (4468947137000000000 : Int) * 1 * (4526791192511800441 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G007082E0AtanMagnitude) = N3.frac (4468947137000000000) (4526791192511800441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G007082E0AtanReduced = N3.frac (4468947137000000000) (4526791192511800441) := by simp only [q11EdgeS005G007082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4526791192511800441 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4526791192511800441 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4468947137000000000 : Int) * 4526791192511800441 = (4468947137000000000 : Int) * 4526791192511800441 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G007082E0AtanMagnitude) = q11EdgeS005G007082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G007082E0AtanIndex_exact : atIdx q11EdgeS005G007082E0AtanReduced = q11EdgeS005G007082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G007082E0AtanReduced = N3.frac (4468947137000000000) (4526791192511800441) := by simp only [q11EdgeS005G007082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4526791192511800441 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4526791192511800441 ≤ (4468947137000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4526791192511800441 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4526791192511800441 ≤ (4468947137000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (4526791192511800441 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 4526791192511800441 ≤ (4468947137000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G007082E0AtanIndex]
theorem q11EdgeS005G007082E0AtanRatio_exact : (q11EdgeS005G007082E0AtanReduced - (q11EdgeS005G007082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082E0AtanReduced * ((q11EdgeS005G007082E0AtanIndex : Rat) / 4)) = q11EdgeS005G007082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G007082E0AtanReduced = N3.frac (4468947137000000000) (4526791192511800441) := by simp only [q11EdgeS005G007082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G007082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G007082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G007082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4526791192511800441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18107164770047201764 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4468947137000000000 : Int) * 4 - (3 : Int) * 4526791192511800441) * (18107164770047201764 : Int) = (4295414970464598677 : Int) * 4526791192511800441 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082E0AtanReduced - ((q11EdgeS005G007082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (4295414970464598677) (18107164770047201764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4526791192511800441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4526791192511800441 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4468947137000000000 : Int) * (3 : Int) * (4526791192511800441 : Int) = (3351710352750000000 : Int) * 4526791192511800441 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082E0AtanReduced * ((q11EdgeS005G007082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3351710352750000000) (4526791192511800441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4526791192511800441 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4526791192511800441 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4526791192511800441 + (3351710352750000000 : Int) * 1) * (4526791192511800441 : Int) = (7878501545261800441 : Int) * 1 * 4526791192511800441 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082E0AtanReduced * ((q11EdgeS005G007082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7878501545261800441) (4526791192511800441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18107164770047201764 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4526791192511800441 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31514006181047201764 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7878501545261800441 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4295414970464598677 : Int) * 4526791192511800441 * (31514006181047201764 : Int) = (4295414970464598677 : Int) * 18107164770047201764 * (7878501545261800441 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082E0AtanReduced - ((q11EdgeS005G007082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082E0AtanReduced * ((q11EdgeS005G007082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4295414970464598677) (31514006181047201764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082E0AtanRatio = N3.frac (4295414970464598677) (31514006181047201764) := by simp only [q11EdgeS005G007082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (31514006181047201764 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (31514006181047201764 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4295414970464598677 : Int) * 31514006181047201764 = (4295414970464598677 : Int) * 31514006181047201764 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082E0AtanReduced - ((q11EdgeS005G007082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082E0AtanReduced * ((q11EdgeS005G007082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082E0AtanDown_exact : rdn q11EdgeS005G007082E0AtanRatio = q11EdgeS005G007082E0AtanDown := by
  have hBridge1 : q11EdgeS005G007082E0AtanRatio = N3.frac (4295414970464598677) (31514006181047201764) := by simp only [q11EdgeS005G007082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (31514006181047201764 : Nat) := by decide +kernel
  have hInt3 : (149865386171 : Int) * 31514006181047201764 ≤ (4295414970464598677 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4295414970464598677 : Int) * 1099511627776 < ((149865386171 : Int)+1) * 31514006181047201764 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082E0AtanRatio) = N3.frac (149865386171) 1099511627776 := root129_rdn_cert (149865386171 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (149865386171 : Int) * 1099511627776 = (149865386171 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082E0AtanRatio) = q11EdgeS005G007082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082E0AtanUp_exact : rup q11EdgeS005G007082E0AtanRatio = q11EdgeS005G007082E0AtanUp := by
  have hBridge1 : q11EdgeS005G007082E0AtanRatio = N3.frac (4295414970464598677) (31514006181047201764) := by simp only [q11EdgeS005G007082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (31514006181047201764 : Nat) := by decide +kernel
  have hInt3 : ((149865386172 : Int)-1) * 31514006181047201764 < (4295414970464598677 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4295414970464598677 : Int) * 1099511627776 ≤ (149865386172 : Int) * 31514006181047201764 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082E0AtanRatio) = N3.frac (149865386172) 1099511627776 := root129_rup_cert (149865386172 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082E0AtanUp = N3.frac (37466346543) (274877906944) := by simp only [q11EdgeS005G007082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (149865386172 : Int) * 274877906944 = (37466346543 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082E0AtanRatio) = q11EdgeS005G007082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082E0AtanH0 : Rat := ((8892696013549885149049172417964350252202593564706748934412447536565191964586206544347645557526614525420234527969099041496093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G007082E0AtanH1 : Rat := ((2439924626070246728339069537593236585892587638442308780909851201791218786673987200820070348453384667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G007082E0AtanH2 : Rat := ((1208407957672807655238874028575582525050312945479439993587036703136735997293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G007082E0AtanH3 : Rat := ((142629735092302677688313729639522731298389865279695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G007082E0AtanH4 : Rat := ((13096047310011274299396767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G007082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082E0AtanP1 : Rat := ((22459633972182958041241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G007082E0AtanP2 : Rat := ((504435158164434838061047354923358743456820081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G007082E0AtanP3 : Rat := ((11329429015073424319567076809498839749323750839699002559282314960521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G007082E0AtanP4 : Rat := ((254454828792378391063096488220655959130673781809165669042962483516389028747320952404846561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G007082E0AtanP5 : Rat := ((5714962317131300003659590642253141644940561500849555105693787690374744735881421553240239200261319607235715022201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G007082E0AtanP6 : Rat := ((128355961807587581458025135619243453548085524971472824542992374399660060403003623566939723796618679089003077495014027683411973788591441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G007082E0AtanH6_exact : hsum (-q11EdgeS005G007082E0AtanDown ^ 2) 6 0 = q11EdgeS005G007082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge8 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (-22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082E0AtanH5_exact : hsum (-q11EdgeS005G007082E0AtanDown ^ 2) 5 1 = q11EdgeS005G007082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge8 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (-22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-22459633972182958041241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH6)) = q11EdgeS005G007082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082E0AtanDown ^ 2) 5 0 q11EdgeS005G007082E0AtanH6 q11EdgeS005G007082E0AtanH5 q11EdgeS005G007082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9ec08a6ec52b2ce6 : q11EdgeS005G007082E0AtanH4 = N3.frac (13096047310011274299396767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanH4_exact : hsum (-q11EdgeS005G007082E0AtanDown ^ 2) 4 2 = q11EdgeS005G007082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge8 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (-22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E0AtanH4 = N3.frac (13096047310011274299396767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ec08a6ec52b2ce6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22459633972182958041241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-22459633972182958041241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH5) = N3.frac (-22459633972182958041241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-22459633972182958041241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13096047310011274299396767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH5)) = N3.frac (13096047310011274299396767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13096047310011274299396767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13096047310011274299396767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH5)) = q11EdgeS005G007082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082E0AtanDown ^ 2) 4 1 q11EdgeS005G007082E0AtanH5 q11EdgeS005G007082E0AtanH4 q11EdgeS005G007082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b5cfe9e67c50a483 : q11EdgeS005G007082E0AtanH3 = N3.frac (142629735092302677688313729639522731298389865279695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanH3_exact : hsum (-q11EdgeS005G007082E0AtanDown ^ 2) 3 3 = q11EdgeS005G007082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge8 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (-22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E0AtanH3 = N3.frac (142629735092302677688313729639522731298389865279695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5cfe9e67c50a483
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082E0AtanH4 = N3.frac (13096047310011274299396767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ec08a6ec52b2ce6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22459633972182958041241 : Int) * (13096047310011274299396767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-294132429065244459121581257055612521078208067847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH4) = N3.frac (-294132429065244459121581257055612521078208067847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-294132429065244459121581257055612521078208067847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142629735092302677688313729639522731298389865279695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH4)) = N3.frac (142629735092302677688313729639522731298389865279695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142629735092302677688313729639522731298389865279695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142629735092302677688313729639522731298389865279695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH4)) = q11EdgeS005G007082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082E0AtanDown ^ 2) 3 2 q11EdgeS005G007082E0AtanH4 q11EdgeS005G007082E0AtanH3 q11EdgeS005G007082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dec9ba5190b63568 : q11EdgeS005G007082E0AtanH2 = N3.frac (1208407957672807655238874028575582525050312945479439993587036703136735997293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanH2_exact : hsum (-q11EdgeS005G007082E0AtanDown ^ 2) 2 4 = q11EdgeS005G007082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge8 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (-22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E0AtanH2 = N3.frac (1208407957672807655238874028575582525050312945479439993587036703136735997293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dec9ba5190b63568
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082E0AtanH3 = N3.frac (142629735092302677688313729639522731298389865279695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5cfe9e67c50a483
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-22459633972182958041241 : Int) * (142629735092302677688313729639522731298389865279695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-3203411643722537032470227887852001283626679011072788878247278871809901495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH3) = N3.frac (-3203411643722537032470227887852001283626679011072788878247278871809901495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-3203411643722537032470227887852001283626679011072788878247278871809901495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1208407957672807655238874028575582525050312945479439993587036703136735997293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH3)) = N3.frac (1208407957672807655238874028575582525050312945479439993587036703136735997293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1208407957672807655238874028575582525050312945479439993587036703136735997293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1208407957672807655238874028575582525050312945479439993587036703136735997293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH3)) = q11EdgeS005G007082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082E0AtanDown ^ 2) 2 3 q11EdgeS005G007082E0AtanH3 q11EdgeS005G007082E0AtanH2 q11EdgeS005G007082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_286b83e75b939835 : q11EdgeS005G007082E0AtanH1 = N3.frac (2439924626070246728339069537593236585892587638442308780909851201791218786673987200820070348453384667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanH1_exact : hsum (-q11EdgeS005G007082E0AtanDown ^ 2) 1 5 = q11EdgeS005G007082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge8 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (-22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E0AtanH1 = N3.frac (2439924626070246728339069537593236585892587638442308780909851201791218786673987200820070348453384667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_286b83e75b939835
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082E0AtanH2 = N3.frac (1208407957672807655238874028575582525050312945479439993587036703136735997293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dec9ba5190b63568
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-22459633972182958041241 : Int) * (1208407957672807655238874028575582525050312945479439993587036703136735997293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-27140400418404416827180533032596106473536084879625168378981855243444996602652634456450861958360613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH2) = N3.frac (-27140400418404416827180533032596106473536084879625168378981855243444996602652634456450861958360613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-27140400418404416827180533032596106473536084879625168378981855243444996602652634456450861958360613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2439924626070246728339069537593236585892587638442308780909851201791218786673987200820070348453384667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH2)) = N3.frac (2439924626070246728339069537593236585892587638442308780909851201791218786673987200820070348453384667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2439924626070246728339069537593236585892587638442308780909851201791218786673987200820070348453384667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2439924626070246728339069537593236585892587638442308780909851201791218786673987200820070348453384667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH2)) = q11EdgeS005G007082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082E0AtanDown ^ 2) 1 4 q11EdgeS005G007082E0AtanH2 q11EdgeS005G007082E0AtanH1 q11EdgeS005G007082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_19c2405133d2c9de : q11EdgeS005G007082E0AtanH0 = N3.frac (8892696013549885149049172417964350252202593564706748934412447536565191964586206544347645557526614525420234527969099041496093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanH0_exact : hsum (-q11EdgeS005G007082E0AtanDown ^ 2) 0 6 = q11EdgeS005G007082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge8 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (-22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082E0AtanH0 = N3.frac (8892696013549885149049172417964350252202593564706748934412447536565191964586206544347645557526614525420234527969099041496093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19c2405133d2c9de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082E0AtanH1 = N3.frac (2439924626070246728339069537593236585892587638442308780909851201791218786673987200820070348453384667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_286b83e75b939835
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-22459633972182958041241 : Int) * (2439924626070246728339069537593236585892587638442308780909851201791218786673987200820070348453384667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-54799814021253114108587513026085892349837007446510537545787133848152045702148195044075591589063060505169962916471023051747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH1) = N3.frac (-54799814021253114108587513026085892349837007446510537545787133848152045702148195044075591589063060505169962916471023051747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-54799814021253114108587513026085892349837007446510537545787133848152045702148195044075591589063060505169962916471023051747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8892696013549885149049172417964350252202593564706748934412447536565191964586206544347645557526614525420234527969099041496093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH1)) = N3.frac (8892696013549885149049172417964350252202593564706748934412447536565191964586206544347645557526614525420234527969099041496093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8892696013549885149049172417964350252202593564706748934412447536565191964586206544347645557526614525420234527969099041496093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8892696013549885149049172417964350252202593564706748934412447536565191964586206544347645557526614525420234527969099041496093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082E0AtanDown ^ 2)) * q11EdgeS005G007082E0AtanH1)) = q11EdgeS005G007082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082E0AtanDown ^ 2) 0 5 q11EdgeS005G007082E0AtanH1 q11EdgeS005G007082E0AtanH0 q11EdgeS005G007082E0AtanH1_exact hBridge33
theorem q11EdgeS005G007082E0AtanP0_exact : (q11EdgeS005G007082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G007082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b9a2be9b46c49add : q11EdgeS005G007082E0AtanP1 = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanP1_exact : (q11EdgeS005G007082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G007082E0AtanP1 = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9a2be9b46c49add
  have hBridge2 : q11EdgeS005G007082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge10 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22459633972182958041241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082E0AtanP0 * (q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22459633972182958041241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (22459633972182958041241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082E0AtanP0 * (q11EdgeS005G007082E0AtanDown ^ 2)) = q11EdgeS005G007082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E0AtanDown ^ 2) 0 q11EdgeS005G007082E0AtanP0 q11EdgeS005G007082E0AtanP1 q11EdgeS005G007082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1753d9c42a332339 : q11EdgeS005G007082E0AtanP2 = N3.frac (504435158164434838061047354923358743456820081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanP2_exact : (q11EdgeS005G007082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G007082E0AtanP2 = N3.frac (504435158164434838061047354923358743456820081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1753d9c42a332339
  have hBridge2 : q11EdgeS005G007082E0AtanP1 = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9a2be9b46c49add
  have hBridge3 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge10 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22459633972182958041241 : Int) * (22459633972182958041241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (504435158164434838061047354923358743456820081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082E0AtanP1 * (q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (504435158164434838061047354923358743456820081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (504435158164434838061047354923358743456820081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (504435158164434838061047354923358743456820081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082E0AtanP1 * (q11EdgeS005G007082E0AtanDown ^ 2)) = q11EdgeS005G007082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E0AtanDown ^ 2) 1 q11EdgeS005G007082E0AtanP1 q11EdgeS005G007082E0AtanP2 q11EdgeS005G007082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d6226464c4ac1238 : q11EdgeS005G007082E0AtanP3 = N3.frac (11329429015073424319567076809498839749323750839699002559282314960521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanP3_exact : (q11EdgeS005G007082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G007082E0AtanP3 = N3.frac (11329429015073424319567076809498839749323750839699002559282314960521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d6226464c4ac1238
  have hBridge2 : q11EdgeS005G007082E0AtanP2 = N3.frac (504435158164434838061047354923358743456820081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1753d9c42a332339
  have hBridge3 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge10 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (504435158164434838061047354923358743456820081 : Int) * (22459633972182958041241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11329429015073424319567076809498839749323750839699002559282314960521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082E0AtanP2 * (q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (11329429015073424319567076809498839749323750839699002559282314960521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11329429015073424319567076809498839749323750839699002559282314960521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11329429015073424319567076809498839749323750839699002559282314960521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082E0AtanP2 * (q11EdgeS005G007082E0AtanDown ^ 2)) = q11EdgeS005G007082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E0AtanDown ^ 2) 2 q11EdgeS005G007082E0AtanP2 q11EdgeS005G007082E0AtanP3 q11EdgeS005G007082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d51a31f0d21cc78f : q11EdgeS005G007082E0AtanP4 = N3.frac (254454828792378391063096488220655959130673781809165669042962483516389028747320952404846561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanP4_exact : (q11EdgeS005G007082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G007082E0AtanP4 = N3.frac (254454828792378391063096488220655959130673781809165669042962483516389028747320952404846561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d51a31f0d21cc78f
  have hBridge2 : q11EdgeS005G007082E0AtanP3 = N3.frac (11329429015073424319567076809498839749323750839699002559282314960521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d6226464c4ac1238
  have hBridge3 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge10 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11329429015073424319567076809498839749323750839699002559282314960521 : Int) * (22459633972182958041241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (254454828792378391063096488220655959130673781809165669042962483516389028747320952404846561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082E0AtanP3 * (q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (254454828792378391063096488220655959130673781809165669042962483516389028747320952404846561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (254454828792378391063096488220655959130673781809165669042962483516389028747320952404846561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (254454828792378391063096488220655959130673781809165669042962483516389028747320952404846561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082E0AtanP3 * (q11EdgeS005G007082E0AtanDown ^ 2)) = q11EdgeS005G007082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E0AtanDown ^ 2) 3 q11EdgeS005G007082E0AtanP3 q11EdgeS005G007082E0AtanP4 q11EdgeS005G007082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_62c923d0cda3cc1e : q11EdgeS005G007082E0AtanP5 = N3.frac (5714962317131300003659590642253141644940561500849555105693787690374744735881421553240239200261319607235715022201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanP5_exact : (q11EdgeS005G007082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G007082E0AtanP5 = N3.frac (5714962317131300003659590642253141644940561500849555105693787690374744735881421553240239200261319607235715022201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_62c923d0cda3cc1e
  have hBridge2 : q11EdgeS005G007082E0AtanP4 = N3.frac (254454828792378391063096488220655959130673781809165669042962483516389028747320952404846561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d51a31f0d21cc78f
  have hBridge3 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge10 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (254454828792378391063096488220655959130673781809165669042962483516389028747320952404846561 : Int) * (22459633972182958041241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5714962317131300003659590642253141644940561500849555105693787690374744735881421553240239200261319607235715022201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082E0AtanP4 * (q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (5714962317131300003659590642253141644940561500849555105693787690374744735881421553240239200261319607235715022201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5714962317131300003659590642253141644940561500849555105693787690374744735881421553240239200261319607235715022201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5714962317131300003659590642253141644940561500849555105693787690374744735881421553240239200261319607235715022201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082E0AtanP4 * (q11EdgeS005G007082E0AtanDown ^ 2)) = q11EdgeS005G007082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E0AtanDown ^ 2) 4 q11EdgeS005G007082E0AtanP4 q11EdgeS005G007082E0AtanP5 q11EdgeS005G007082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_21e3a4ae6112c37b : q11EdgeS005G007082E0AtanP6 = N3.frac (128355961807587581458025135619243453548085524971472824542992374399660060403003623566939723796618679089003077495014027683411973788591441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanP6_exact : (q11EdgeS005G007082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G007082E0AtanP6 = N3.frac (128355961807587581458025135619243453548085524971472824542992374399660060403003623566939723796618679089003077495014027683411973788591441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_21e3a4ae6112c37b
  have hBridge2 : q11EdgeS005G007082E0AtanP5 = N3.frac (5714962317131300003659590642253141644940561500849555105693787690374744735881421553240239200261319607235715022201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_62c923d0cda3cc1e
  have hBridge3 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (149865386171 : Int) * (149865386171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22459633972182958041241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082E0AtanDown ^ 2) = (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanDown) := pow_two q11EdgeS005G007082E0AtanDown
  have hBridge10 : (q11EdgeS005G007082E0AtanDown ^ 2) = N3.frac (22459633972182958041241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5714962317131300003659590642253141644940561500849555105693787690374744735881421553240239200261319607235715022201 : Int) * (22459633972182958041241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (128355961807587581458025135619243453548085524971472824542992374399660060403003623566939723796618679089003077495014027683411973788591441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082E0AtanP5 * (q11EdgeS005G007082E0AtanDown ^ 2)) = N3.frac (128355961807587581458025135619243453548085524971472824542992374399660060403003623566939723796618679089003077495014027683411973788591441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128355961807587581458025135619243453548085524971472824542992374399660060403003623566939723796618679089003077495014027683411973788591441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (128355961807587581458025135619243453548085524971472824542992374399660060403003623566939723796618679089003077495014027683411973788591441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082E0AtanP5 * (q11EdgeS005G007082E0AtanDown ^ 2)) = q11EdgeS005G007082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082E0AtanDown ^ 2) 5 q11EdgeS005G007082E0AtanP5 q11EdgeS005G007082E0AtanP6 q11EdgeS005G007082E0AtanP5_exact hBridge19
def q11EdgeS005G007082E0AtanSeries : QI := ⟨((20944875792854445042654400101308372910583887708820633319338742399218923640723048679979527769952341907814350062237314410842108259696219764658219773111519615997949 : Rat) / (45045 * 2 ^ 520)), ((20944875793128370488484038555216215191103776677040072356285950342268134379923874505811573887174471241782785190755747019963682196964392995202891536425041268484099 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G007082E0AtanShifted : QI := ⟨((11485875133208161008132920000360591364102497537832900687470816799687753008923681280809505121356242242036758379846195847876137074582528224837652256125730906018547507299219232109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11485875133234284574377450760096474498737046567084643023332324100979856617559003148665678876388800973344967367847564391437695806943509961799952827880972802704759922856335420051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G007082E0AtanPositive : QI := ⟨((11675497845226212355595517867768923958192386246847283534555458225692760536625698503942927071311086378141709458150288702972533408516222133607150944097642141438724996875810592109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11675497845252335921913773567471147948094307341045825472322764847466869071982157801637045999773169392112276896806067422913522986220466842268756611513438741889981004195558501011 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G007082E0AtanValue : QI := ⟨((217656088407 : Rat) / 274877906944), ((870624353631 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9ebcfcbac90e5939 : q11EdgeS005G007082E0AtanSeries.lo = N3.frac (20944875792854445042654400101308372910583887708820633319338742399218923640723048679979527769952341907814350062237314410842108259696219764658219773111519615997949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c78ead38dbd4126 : q11EdgeS005G007082E0AtanSeries.hi = N3.frac (20944875793128370488484038555216215191103776677040072356285950342268134379923874505811573887174471241782785190755747019963682196964392995202891536425041268484099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanSeries_exact : atser q11EdgeS005G007082E0AtanRatio = q11EdgeS005G007082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082E0AtanRatio q11EdgeS005G007082E0AtanDown q11EdgeS005G007082E0AtanUp q11EdgeS005G007082E0AtanH0 q11EdgeS005G007082E0AtanP6 q11EdgeS005G007082E0AtanSeries
    q11EdgeS005G007082E0AtanDown_exact q11EdgeS005G007082E0AtanUp_exact q11EdgeS005G007082E0AtanH0_exact q11EdgeS005G007082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082E0AtanDown = N3.frac (149865386171) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082E0AtanUp = N3.frac (37466346543) (274877906944) := by simp only [q11EdgeS005G007082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082E0AtanH0 = N3.frac (8892696013549885149049172417964350252202593564706748934412447536565191964586206544347645557526614525420234527969099041496093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19c2405133d2c9de
  have hBridge7 : q11EdgeS005G007082E0AtanP6 = N3.frac (128355961807587581458025135619243453548085524971472824542992374399660060403003623566939723796618679089003077495014027683411973788591441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_21e3a4ae6112c37b
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (149865386171 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G007082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (149865386171 : Int) * (8892696013549885149049172417964350252202593564706748934412447536565191964586206544347645557526614525420234527969099041496093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1332707322171965786434952117886189168257442927902536405425664201056620136689457999988627338753358681462361343591476928208757931032729903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanH0) = N3.frac (1332707322171965786434952117886189168257442927902536405425664201056620136689457999988627338753358681462361343591476928208757931032729903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (149865386171 : Int) * (128355961807587581458025135619243453548085524971472824542992374399660060403003623566939723796618679089003077495014027683411973788591441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19236115783644240093110856176602567384847537317585038608767678781313269243421323934171738175460336605705368688197716585836619982712586219610362411 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanP6) = N3.frac (19236115783644240093110856176602567384847537317585038608767678781313269243421323934171738175460336605705368688197716585836619982712586219610362411) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (19236115783644240093110856176602567384847537317585038608767678781313269243421323934171738175460336605705368688197716585836619982712586219610362411 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19236115783644240093110856176602567384847537317585038608767678781313269243421323934171738175460336605705368688197716585836619982712586219610362411 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanP6) / (13 : Rat)) = N3.frac (19236115783644240093110856176602567384847537317585038608767678781313269243421323934171738175460336605705368688197716585836619982712586219610362411) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1332707322171965786434952117886189168257442927902536405425664201056620136689457999988627338753358681462361343591476928208757931032729903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19236115783644240093110856176602567384847537317585038608767678781313269243421323934171738175460336605705368688197716585836619982712586219610362411 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (20944875792854445042654400101308372910583887708820633319338742399218923640723048679979527769952341907814350062237314410842108259696219764658219773111519615997949 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanH0) - ((q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanP6) / (13 : Rat))) = N3.frac (20944875792854445042654400101308372910583887708820633319338742399218923640723048679979527769952341907814350062237314410842108259696219764658219773111519615997949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1332707322171965786434952117886189168257442927902536405425664201056620136689457999988627338753358681462361343591476928208757931032729903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19236115783644240093110856176602567384847537317585038608767678781313269243421323934171738175460336605705368688197716585836619982712586219610362411 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (20944875792987751325035054685153631143887743500797626752949606716777683654677549635836437544816152053370290194914852615851318435636067541138417995613419427506179 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanH0) + ((q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanP6) / (13 : Rat))) = N3.frac (20944875792987751325035054685153631143887743500797626752949606716777683654677549635836437544816152053370290194914852615851318435636067541138417995613419427506179) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((37466346543 : Int) * 1099511627776 - (149865386171 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G007082E0AtanUp - q11EdgeS005G007082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((20944875792987751325035054685153631143887743500797626752949606716777683654677549635836437544816152053370290194914852615851318435636067541138417995613419427506179 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (20944875793128370488484038555216215191103776677040072356285950342268134379923874505811573887174471241782785190755747019963682196964392995202891536425041268484099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanH0) + ((q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G007082E0AtanUp - q11EdgeS005G007082E0AtanDown)) = N3.frac (20944875793128370488484038555216215191103776677040072356285950342268134379923874505811573887174471241782785190755747019963682196964392995202891536425041268484099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G007082E0AtanSeries.lo = N3.frac (20944875792854445042654400101308372910583887708820633319338742399218923640723048679979527769952341907814350062237314410842108259696219764658219773111519615997949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ebcfcbac90e5939
  have hBridge52 : q11EdgeS005G007082E0AtanSeries.hi = N3.frac (20944875793128370488484038555216215191103776677040072356285950342268134379923874505811573887174471241782785190755747019963682196964392995202891536425041268484099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c78ead38dbd4126
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (20944875792854445042654400101308372910583887708820633319338742399218923640723048679979527769952341907814350062237314410842108259696219764658219773111519615997949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (20944875792854445042654400101308372910583887708820633319338742399218923640723048679979527769952341907814350062237314410842108259696219764658219773111519615997949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanH0) - ((q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanP6) / (13 : Rat))) = q11EdgeS005G007082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (20944875793128370488484038555216215191103776677040072356285950342268134379923874505811573887174471241782785190755747019963682196964392995202891536425041268484099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (20944875793128370488484038555216215191103776677040072356285950342268134379923874505811573887174471241782785190755747019963682196964392995202891536425041268484099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanH0) + ((q11EdgeS005G007082E0AtanDown * q11EdgeS005G007082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G007082E0AtanUp - q11EdgeS005G007082E0AtanDown)) = q11EdgeS005G007082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c0e470fa8994690 : q11EdgeS005G007082E0AtanShifted.lo = N3.frac (11485875133208161008132920000360591364102497537832900687470816799687753008923681280809505121356242242036758379846195847876137074582528224837652256125730906018547507299219232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7f04289686d385e : q11EdgeS005G007082E0AtanShifted.hi = N3.frac (11485875133234284574377450760096474498737046567084643023332324100979856617559003148665678876388800973344967367847564391437695806943509961799952827880972802704759922856335420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanShifted_exact : atanS q11EdgeS005G007082E0AtanReduced = q11EdgeS005G007082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082E0AtanReduced q11EdgeS005G007082E0AtanRatio q11EdgeS005G007082E0AtanIndex q11EdgeS005G007082E0AtanSeries q11EdgeS005G007082E0AtanShifted
    q11EdgeS005G007082E0AtanIndex_exact q11EdgeS005G007082E0AtanRatio_exact q11EdgeS005G007082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082E0AtanSeries.lo = N3.frac (20944875792854445042654400101308372910583887708820633319338742399218923640723048679979527769952341907814350062237314410842108259696219764658219773111519615997949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ebcfcbac90e5939
  have hBridge9 : q11EdgeS005G007082E0AtanSeries.hi = N3.frac (20944875793128370488484038555216215191103776677040072356285950342268134379923874505811573887174471241782785190755747019963682196964392995202891536425041268484099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c78ead38dbd4126
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (20944875792854445042654400101308372910583887708820633319338742399218923640723048679979527769952341907814350062237314410842108259696219764658219773111519615997949 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11485875133208161008132920000360591364102497537832900687470816799687753008923681280809505121356242242036758379846195847876137074582528224837652256125730906018547507299219232109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G007082E0AtanSeries.lo) = N3.frac (11485875133208161008132920000360591364102497537832900687470816799687753008923681280809505121356242242036758379846195847876137074582528224837652256125730906018547507299219232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (20944875793128370488484038555216215191103776677040072356285950342268134379923874505811573887174471241782785190755747019963682196964392995202891536425041268484099 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11485875133234284574377450760096474498737046567084643023332324100979856617559003148665678876388800973344967367847564391437695806943509961799952827880972802704759922856335420051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G007082E0AtanSeries.hi) = N3.frac (11485875133234284574377450760096474498737046567084643023332324100979856617559003148665678876388800973344967367847564391437695806943509961799952827880972802704759922856335420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082E0AtanShifted.lo = N3.frac (11485875133208161008132920000360591364102497537832900687470816799687753008923681280809505121356242242036758379846195847876137074582528224837652256125730906018547507299219232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c0e470fa8994690
  have hBridge21 : q11EdgeS005G007082E0AtanShifted.hi = N3.frac (11485875133234284574377450760096474498737046567084643023332324100979856617559003148665678876388800973344967367847564391437695806943509961799952827880972802704759922856335420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7f04289686d385e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11485875133208161008132920000360591364102497537832900687470816799687753008923681280809505121356242242036758379846195847876137074582528224837652256125730906018547507299219232109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11485875133208161008132920000360591364102497537832900687470816799687753008923681280809505121356242242036758379846195847876137074582528224837652256125730906018547507299219232109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G007082E0AtanSeries.lo) = q11EdgeS005G007082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11485875133234284574377450760096474498737046567084643023332324100979856617559003148665678876388800973344967367847564391437695806943509961799952827880972802704759922856335420051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11485875133234284574377450760096474498737046567084643023332324100979856617559003148665678876388800973344967367847564391437695806943509961799952827880972802704759922856335420051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G007082E0AtanSeries.hi) = q11EdgeS005G007082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_108490c2b4a93e3b : q11EdgeS005G007082E0AtanPositive.lo = N3.frac (11675497845226212355595517867768923958192386246847283534555458225692760536625698503942927071311086378141709458150288702972533408516222133607150944097642141438724996875810592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92fb943b957e621f : q11EdgeS005G007082E0AtanPositive.hi = N3.frac (11675497845252335921913773567471147948094307341045825472322764847466869071982157801637045999773169392112276896806067422913522986220466842268756611513438741889981004195558501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082E0AtanPositive_exact : atanP q11EdgeS005G007082E0AtanMagnitude = q11EdgeS005G007082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082E0AtanMagnitude q11EdgeS005G007082E0AtanReduced q11EdgeS005G007082E0AtanShifted q11EdgeS005G007082E0AtanPositive
    q11EdgeS005G007082E0AtanReduced_exact q11EdgeS005G007082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082E0AtanMagnitude = N3.frac (4526791192511800441) (4468947137000000000) := by simp only [q11EdgeS005G007082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4468947137000000000 < (4526791192511800441 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G007082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G007082E0AtanShifted.lo = N3.frac (11485875133208161008132920000360591364102497537832900687470816799687753008923681280809505121356242242036758379846195847876137074582528224837652256125730906018547507299219232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c0e470fa8994690
  have hBridge24 : q11EdgeS005G007082E0AtanShifted.hi = N3.frac (11485875133234284574377450760096474498737046567084643023332324100979856617559003148665678876388800973344967367847564391437695806943509961799952827880972802704759922856335420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7f04289686d385e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11485875133234284574377450760096474498737046567084643023332324100979856617559003148665678876388800973344967367847564391437695806943509961799952827880972802704759922856335420051 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11675497845226212355595517867768923958192386246847283534555458225692760536625698503942927071311086378141709458150288702972533408516222133607150944097642141438724996875810592109 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G007082E0AtanShifted.hi) = N3.frac (11675497845226212355595517867768923958192386246847283534555458225692760536625698503942927071311086378141709458150288702972533408516222133607150944097642141438724996875810592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11485875133208161008132920000360591364102497537832900687470816799687753008923681280809505121356242242036758379846195847876137074582528224837652256125730906018547507299219232109 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11675497845252335921913773567471147948094307341045825472322764847466869071982157801637045999773169392112276896806067422913522986220466842268756611513438741889981004195558501011 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G007082E0AtanShifted.lo) = N3.frac (11675497845252335921913773567471147948094307341045825472322764847466869071982157801637045999773169392112276896806067422913522986220466842268756611513438741889981004195558501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G007082E0AtanPositive.lo = N3.frac (11675497845226212355595517867768923958192386246847283534555458225692760536625698503942927071311086378141709458150288702972533408516222133607150944097642141438724996875810592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_108490c2b4a93e3b
  have hBridge46 : q11EdgeS005G007082E0AtanPositive.hi = N3.frac (11675497845252335921913773567471147948094307341045825472322764847466869071982157801637045999773169392112276896806067422913522986220466842268756611513438741889981004195558501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92fb943b957e621f
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (11675497845226212355595517867768923958192386246847283534555458225692760536625698503942927071311086378141709458150288702972533408516222133607150944097642141438724996875810592109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11675497845226212355595517867768923958192386246847283534555458225692760536625698503942927071311086378141709458150288702972533408516222133607150944097642141438724996875810592109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G007082E0AtanShifted.hi) = q11EdgeS005G007082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (11675497845252335921913773567471147948094307341045825472322764847466869071982157801637045999773169392112276896806067422913522986220466842268756611513438741889981004195558501011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11675497845252335921913773567471147948094307341045825472322764847466869071982157801637045999773169392112276896806067422913522986220466842268756611513438741889981004195558501011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G007082E0AtanShifted.lo) = q11EdgeS005G007082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G007082E0AtanValue_exact : atanI q11EdgeS005G007082E0AtanArgument = q11EdgeS005G007082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082E0AtanArgument q11EdgeS005G007082E0AtanMagnitude q11EdgeS005G007082E0AtanPositive q11EdgeS005G007082E0AtanValue
    q11EdgeS005G007082E0AtanMagnitude_exact q11EdgeS005G007082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082E0AtanArgument = N3.frac (4526791192511800441) (4468947137000000000) := by simp only [q11EdgeS005G007082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4468947137000000000 ≤ (4526791192511800441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082E0AtanPositive.lo = N3.frac (11675497845226212355595517867768923958192386246847283534555458225692760536625698503942927071311086378141709458150288702972533408516222133607150944097642141438724996875810592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_108490c2b4a93e3b
  have hBridge10 : q11EdgeS005G007082E0AtanPositive.hi = N3.frac (11675497845252335921913773567471147948094307341045825472322764847466869071982157801637045999773169392112276896806067422913522986220466842268756611513438741889981004195558501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92fb943b957e621f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (870624353628 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (11675497845226212355595517867768923958192386246847283534555458225692760536625698503942927071311086378141709458150288702972533408516222133607150944097642141438724996875810592109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8131019346970560142094383403225504975339920742518566753372441927909307614057084971430330520040632029287177822882840568783646749179277141584237414975015300943018649228970819584 rfl
  have hInt13 : (11675497845226212355595517867768923958192386246847283534555458225692760536625698503942927071311086378141709458150288702972533408516222133607150944097642141438724996875810592109 : Int) * 1099511627776 < ((870624353628 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6613968646297610911380029586134415405819943353882418590855044039679727071847771561041359610841403246598991245769753771077372382931663611424480937551328891056981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS005G007082E0AtanPositive.lo) = N3.frac (870624353628) 1099511627776 := root129_rdn_cert (870624353628 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((870624353631 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (11675497845252335921913773567471147948094307341045825472322764847466869071982157801637045999773169392112276896806067422913522986220466842268756611513438741889981004195558501011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7364208286333829679727695048924313084770068670049190887071110673807049045797838281964741244695314908313125396756733134906545210114329369736204287809915668777612876039151681535 rfl
  have hInt17 : (11675497845252335921913773567471147948094307341045825472322764847466869071982157801637045999773169392112276896806067422913522986220466842268756611513438741889981004195558501011 : Int) * 1099511627776 ≤ (870624353631 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7380779706934341373746717940435607296389795426351794457156375293781985640107018250506948886186720367573043671895861204954473921996611383272514064716428523222387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS005G007082E0AtanPositive.hi) = N3.frac (870624353631) 1099511627776 := root129_rup_cert (870624353631 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082E0AtanValue.lo = N3.frac (217656088407) (274877906944) := by simp only [q11EdgeS005G007082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082E0AtanValue.hi = N3.frac (870624353631) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (870624353628 : Int) * 274877906944 = (217656088407 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082E0AtanPositive.lo) = q11EdgeS005G007082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (870624353631 : Int) * 1099511627776 = (870624353631 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082E0AtanPositive.hi) = q11EdgeS005G007082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082E0 : EV := ⟨⟨((86007478441 : Rat) / 274877906944), ((344029913791 : Rat) / 1099511627776)⟩, ⟨((134181264979 : Rat) / 274877906944), ((1073450119871 : Rat) / 2199023255552)⟩, ⟨((217656088407 : Rat) / 274877906944), ((870624353631 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082E0AtU_exact : edge q11EdgeS005G007082E0U q11EdgeS005G007082Y = q11EdgeS005G007082E0 := by
  refine q11Edge082_exact q11EdgeS005G007082E0U q11EdgeS005G007082Y q11EdgeS005G007082E0LogArgument q11EdgeS005G007082E0AtanArgument q11EdgeS005G007082E0LogValue q11EdgeS005G007082E0AtanValue q11EdgeS005G007082E0
    q11EdgeS005G007082E0LogArgument_exact q11EdgeS005G007082E0AtanArgument_exact q11EdgeS005G007082E0LogValue_exact q11EdgeS005G007082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082E0U = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (3904186467964045000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 3904186467964045000 ≤ (4526791192511800441 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082E0LogValue.lo = N3.frac (134181264979) (137438953472) := by simp only [q11EdgeS005G007082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082E0LogValue.hi = N3.frac (1073450119871) (1099511627776) := by simp only [q11EdgeS005G007082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (134181264979 : Int) * (274877906944 : Int) = (134181264979 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.lo) = N3.frac (134181264979) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1073450119871 : Int) * (2199023255552 : Int) = (1073450119871 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.hi) = N3.frac (1073450119871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082E0AtanValue.lo = N3.frac (217656088407) (274877906944) := by simp only [q11EdgeS005G007082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082E0AtanValue.hi = N3.frac (870624353631) (1099511627776) := by simp only [q11EdgeS005G007082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((134181264979 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-140696641965 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.lo) - (1 : Rat)) = N3.frac (-140696641965) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (214634920926608959729565696000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4526791192511800441 : Int) * (-140696641965 : Int) * (214634920926608959729565696000 : Int) = (-127380863932629635136981221313 : Int) * 3904186467964045000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.lo) - (1 : Rat))) = N3.frac (-127380863932629635136981221313) (214634920926608959729565696000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3353670639478264995774464 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (217656088407 : Int) * (3353670639478264995774464 : Int) = (3039667353553379814871875 : Int) * 780837293592809 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082E0AtanValue.lo) = N3.frac (3039667353553379814871875) (3353670639478264995774464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (214634920926608959729565696000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3353670639478264995774464 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (214634920926608959729565696000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-127380863932629635136981221313 : Int) * 3353670639478264995774464 + (3039667353553379814871875 : Int) * 214634920926608959729565696000) * (214634920926608959729565696000 : Int) = (67157846694786673014818778687 : Int) * 214634920926608959729565696000 * 3353670639478264995774464 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082E0AtanValue.lo)) = N3.frac (67157846694786673014818778687) (214634920926608959729565696000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1073450119871 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1125573135681 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1125573135681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4526791192511800441 : Int) * (-1125573135681 : Int) * (8585396837064358389182627840000 : Int) = (-5095234557128640548971288635321 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.hi) - (1 : Rat))) = N3.frac (-5095234557128640548971288635321) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (870624353631 : Int) * (13414682557913059983097856 : Int) = (12158669414255415638896875 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082E0AtanValue.hi) = N3.frac (12158669414255415638896875) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-5095234557128640548971288635321 : Int) * 13414682557913059983097856 + (12158669414255415638896875 : Int) * 8585396837064358389182627840000) * (8585396837064358389182627840000 : Int) = (2686313867994825459922711364679 : Int) * 8585396837064358389182627840000 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082E0AtanValue.hi)) = N3.frac (2686313867994825459922711364679) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (214634920926608959729565696000 : Nat) := by decide +kernel
  have hInt79 : (344029913764 : Int) * 214634920926608959729565696000 ≤ (67157846694786673014818778687 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (67157846694786673014818778687 : Int) * 1099511627776 < ((344029913764 : Int)+1) * 214634920926608959729565696000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082E0AtanValue.lo))) = N3.frac (344029913764) 1099511627776 := root129_rdn_cert (344029913764 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt83 : ((344029913791 : Int)-1) * 8585396837064358389182627840000 < (2686313867994825459922711364679 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2686313867994825459922711364679 : Int) * 1099511627776 ≤ (344029913791 : Int) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082E0AtanValue.hi))) = N3.frac (344029913791) 1099511627776 := root129_rup_cert (344029913791 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082E0.g.lo = N3.frac (86007478441) (274877906944) := by simp only [q11EdgeS005G007082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (344029913764 : Int) * 274877906944 = (86007478441 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082E0AtanValue.lo))) = q11EdgeS005G007082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082E0.g.hi = N3.frac (344029913791) (1099511627776) := by simp only [q11EdgeS005G007082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (344029913791 : Int) * 1099511627776 = (344029913791 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082E0AtanValue.hi))) = q11EdgeS005G007082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082E0.l.lo = N3.frac (134181264979) (274877906944) := by simp only [q11EdgeS005G007082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (134181264979 : Int) * 274877906944 = (134181264979 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.lo) = q11EdgeS005G007082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082E0.l.hi = N3.frac (1073450119871) (2199023255552) := by simp only [q11EdgeS005G007082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1073450119871 : Int) * 2199023255552 = (1073450119871 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082E0LogValue.hi) = q11EdgeS005G007082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082E0.a.lo = N3.frac (217656088407) (274877906944) := by simp only [q11EdgeS005G007082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (217656088407 : Int) * 274877906944 = (217656088407 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082E0AtanValue.lo = q11EdgeS005G007082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082E0.a.hi = N3.frac (870624353631) (1099511627776) := by simp only [q11EdgeS005G007082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (870624353631 : Int) * 1099511627776 = (870624353631 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082E0AtanValue.hi = q11EdgeS005G007082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082E0_exact : edge (q11EdgeS005G007082X) q11EdgeS005G007082Y = q11EdgeS005G007082E0 := by
  rw [q11EdgeS005G007082E0U_exact]
  exact q11EdgeS005G007082E0AtU_exact

end Li2Lean.P0.Q11Data
end
