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

def q11EdgeS005G007082P08U : Rat := ((-353441892443255809 : Rat) / 3904186467964045000)
def q11EdgeS005G007082P08LogArgument : Rat := ((20096409684634366776742376968212244481 : Rat) / 15242671976633564975087412762025000000)
def q11EdgeS005G007082P08AtanArgument : Rat := ((-353441892443255809 : Rat) / 4468947137000000000)
theorem q11EdgeS005G007082P08U_exact : q11EdgeS005G007082X - pinnedEdge 8 = q11EdgeS005G007082P08U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 32 - (40 : Int) * 3904186467964045000) * (3904186467964045000 : Int) = (-353441892443255809 : Int) * 3904186467964045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X - pinnedEdge 8) = N3.frac (-353441892443255809) (3904186467964045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082P08U = N3.frac (-353441892443255809) (3904186467964045000) := by simp only [q11EdgeS005G007082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-353441892443255809 : Int) * 3904186467964045000 = (-353441892443255809 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X - pinnedEdge 8) = q11EdgeS005G007082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082P08LogArgument_exact : q11EdgeS005G007082P08U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082P08LogArgument := by
  have hBridge1 : q11EdgeS005G007082P08U = N3.frac (-353441892443255809) (3904186467964045000) := by simp only [q11EdgeS005G007082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-353441892443255809 : Int) * (-353441892443255809 : Int) * (15242671976633564975087412762025000000 : Int) = (124921171333870007742376968212244481 : Int) * 3904186467964045000 * 3904186467964045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P08U * q11EdgeS005G007082P08U) = N3.frac (124921171333870007742376968212244481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08U ^ 2) = (q11EdgeS005G007082P08U * q11EdgeS005G007082P08U) := pow_two q11EdgeS005G007082P08U
  have hBridge8 : (q11EdgeS005G007082P08U ^ 2) = N3.frac (124921171333870007742376968212244481) (15242671976633564975087412762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((124921171333870007742376968212244481 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 15242671976633564975087412762025000000) * (15242671976633564975087412762025000000 : Int) = (20096409684634366776742376968212244481 : Int) * 15242671976633564975087412762025000000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082P08U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (20096409684634366776742376968212244481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082P08LogArgument = N3.frac (20096409684634366776742376968212244481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20096409684634366776742376968212244481 : Int) * 15242671976633564975087412762025000000 = (20096409684634366776742376968212244481 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082P08U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082P08AtanArgument_exact : q11EdgeS005G007082P08U / q11EdgeS005G007082Y = q11EdgeS005G007082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G007082P08U = N3.frac (-353441892443255809) (3904186467964045000) := by simp only [q11EdgeS005G007082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-353441892443255809 : Int) * 780837293592809 * (4468947137000000000 : Int) = (-353441892443255809 : Int) * 3904186467964045000 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P08U / q11EdgeS005G007082Y) = N3.frac (-353441892443255809) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082P08AtanArgument = N3.frac (-353441892443255809) (4468947137000000000) := by simp only [q11EdgeS005G007082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-353441892443255809 : Int) * 4468947137000000000 = (-353441892443255809 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P08U / q11EdgeS005G007082Y) = q11EdgeS005G007082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082P08LogK : Int := 0
def q11EdgeS005G007082P08LogDown : Rat := ((181203762689 : Rat) / 137438953472)
def q11EdgeS005G007082P08LogUp : Rat := ((1449630101513 : Rat) / 1099511627776)
def q11EdgeS005G007082P08LogY : Rat := ((43764809217 : Rat) / 318642716161)
theorem q11EdgeS005G007082P08LogK_exact : logRed q11EdgeS005G007082P08LogArgument = q11EdgeS005G007082P08LogK := by
  have hBridge1 : q11EdgeS005G007082P08LogArgument = N3.frac (20096409684634366776742376968212244481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15242671976633564975087412762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-7410667735973530422311303498176806079 : Int) * 20096409684634366776742376968212244481 + (9770453309441189561172966175147318659 : Int) * 15242671976633564975087412762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082P08LogArgument.num = (20096409684634366776742376968212244481 : Int) ∧ q11EdgeS005G007082P08LogArgument.den = (15242671976633564975087412762025000000 : Nat) := N3.canonical hInt2 (-7410667735973530422311303498176806079) (9770453309441189561172966175147318659) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 20096409684634366776742376968212244481 := by decide +kernel
  have hInt6 : (20096409684634366776742376968212244481 : Nat) < 2 ^ (123 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 20096409684634366776742376968212244481 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 15242671976633564975087412762025000000 := by decide +kernel
  have hInt9 : (15242671976633564975087412762025000000 : Nat) < 2 ^ (123 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 15242671976633564975087412762025000000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20096409684634366776742376968212244481 : Int) * 1 * (15242671976633564975087412762025000000 : Int) = (20096409684634366776742376968212244481 : Int) * 15242671976633564975087412762025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P08LogArgument / pow2z (0 : Int)) = N3.frac (20096409684634366776742376968212244481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (20096409684634366776742376968212244481 : Int) * 3 ≤ (4 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 15242671976633564975087412762025000000 ≤ (20096409684634366776742376968212244481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (123 : Int) - 123 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 20096409684634366776742376968212244481 : Int) - (Nat.log2 15242671976633564975087412762025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G007082P08LogDown_exact : rdn (q11EdgeS005G007082P08LogArgument / pow2z q11EdgeS005G007082P08LogK) = q11EdgeS005G007082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G007082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P08LogArgument = N3.frac (20096409684634366776742376968212244481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20096409684634366776742376968212244481 : Int) * 1 * (15242671976633564975087412762025000000 : Int) = (20096409684634366776742376968212244481 : Int) * 15242671976633564975087412762025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P08LogArgument / pow2z q11EdgeS005G007082P08LogK) = N3.frac (20096409684634366776742376968212244481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15242671976633564975087412762025000000 : Nat) := by decide +kernel
  have hInt17 : (1449630101512 : Int) * 15242671976633564975087412762025000000 ≤ (20096409684634366776742376968212244481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (20096409684634366776742376968212244481 : Int) * 1099511627776 < ((1449630101512 : Int)+1) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082P08LogArgument / pow2z q11EdgeS005G007082P08LogK)) = N3.frac (1449630101512) 1099511627776 := root129_rdn_cert (1449630101512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P08LogDown = N3.frac (181203762689) (137438953472) := by simp only [q11EdgeS005G007082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1449630101512 : Int) * 137438953472 = (181203762689 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082P08LogArgument / pow2z q11EdgeS005G007082P08LogK)) = q11EdgeS005G007082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P08LogUp_exact : rup (q11EdgeS005G007082P08LogArgument / pow2z q11EdgeS005G007082P08LogK) = q11EdgeS005G007082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G007082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P08LogArgument = N3.frac (20096409684634366776742376968212244481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20096409684634366776742376968212244481 : Int) * 1 * (15242671976633564975087412762025000000 : Int) = (20096409684634366776742376968212244481 : Int) * 15242671976633564975087412762025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P08LogArgument / pow2z q11EdgeS005G007082P08LogK) = N3.frac (20096409684634366776742376968212244481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15242671976633564975087412762025000000 : Nat) := by decide +kernel
  have hInt17 : ((1449630101513 : Int)-1) * 15242671976633564975087412762025000000 < (20096409684634366776742376968212244481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (20096409684634366776742376968212244481 : Int) * 1099511627776 ≤ (1449630101513 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082P08LogArgument / pow2z q11EdgeS005G007082P08LogK)) = N3.frac (1449630101513) 1099511627776 := root129_rup_cert (1449630101513 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P08LogUp = N3.frac (1449630101513) (1099511627776) := by simp only [q11EdgeS005G007082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1449630101513 : Int) * 1099511627776 = (1449630101513 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082P08LogArgument / pow2z q11EdgeS005G007082P08LogK)) = q11EdgeS005G007082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P08LogY_exact : logCoordinate q11EdgeS005G007082P08LogDown = q11EdgeS005G007082P08LogY := by
  have hBridge1 : q11EdgeS005G007082P08LogDown = N3.frac (181203762689) (137438953472) := by simp only [q11EdgeS005G007082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((181203762689 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (43764809217 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082P08LogDown - (1 : Rat)) = N3.frac (43764809217) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((181203762689 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (318642716161 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P08LogDown + (1 : Rat)) = N3.frac (318642716161) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43764809217 : Int) * 137438953472 * (318642716161 : Int) = (43764809217 : Int) * 137438953472 * (318642716161 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082P08LogDown - (1 : Rat)) / (q11EdgeS005G007082P08LogDown + (1 : Rat))) = N3.frac (43764809217) (318642716161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082P08LogDown = ((q11EdgeS005G007082P08LogDown - (1 : Rat)) / (q11EdgeS005G007082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082P08LogDown = N3.frac (43764809217) (318642716161) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43764809217 : Int) * 318642716161 = (43764809217 : Int) * 318642716161 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082P08LogDown = q11EdgeS005G007082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082P08LogH0 : Rat := ((597249954027509140870103663252953942336623089037101880126775420259656762103452555677956365966221317402934150209158036 : Rat) / 593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055)
def q11EdgeS005G007082P08LogH1 : Rat := ((5912200034175610229154428949922922078117937472415776945651066291984789844067702949691388260887 : Rat) / 17535409306375238255243333493671558872850609743306475476395983972760752295272060910942069043365)
def q11EdgeS005G007082P08LogH2 : Rat := ((11671200250298188237218229868764821555652414294450331159130941870350496 : Rat) / 57568731749348600236340153700797807007917419005178642053595861887052855)
def q11EdgeS005G007082P08LogH3 : Rat := ((16441193469266529456006297513247664346942294865 : Rat) / 113398854306419286917804001059291949631739504651)
def q11EdgeS005G007082P08LogH4 : Rat := ((1134103212919259389734932 : Rat) / 10051784875683501447214179)
def q11EdgeS005G007082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P08LogP1 : Rat := ((1915358525800408153089 : Rat) / 101533180562459610577921)
def q11EdgeS005G007082P08LogP2 : Rat := ((3668598282356312784637695678981344060241921 : Rat) / 10308986755129026083436727369026540875612682241)
def q11EdgeS005G007082P08LogP3 : Rat := ((7026680997847896755228593506064437272164770385871621342143443969 : Rat) / 1046704213624520004297093703650869218325771254639611673701742943400961)
def q11EdgeS005G007082P08LogP4 : Rat := ((13458613357307688463279931521195833560760713521284246586693653476806975072737045770241 : Rat) / 106275207917425686395414142385888235593033998444281669553915054380368195728921581278436782081)
def q11EdgeS005G007082P08LogP5 : Rat := ((25778069839370536006648958864932340589162889525124875819466794252044448987438230114268610895633658248424449 : Rat) / 10790459874792919412731973502205534106525230787203907209391252923473354693398655286477818283957890612949711947033601)
def q11EdgeS005G007082P08LogP6 : Rat := ((49374245845516714044484365667728348684701891605498911123765831441824226227059890536646217946092532876076054743543748968242472961 : Rat) / 1095589710819324808591117402301518521940299143824720247502290314746608062395475685987225734552783827487305065131897108648550353497215723521)
theorem q11EdgeS005G007082P08LogH6_exact : hsum (q11EdgeS005G007082P08LogY ^ 2) 6 0 = q11EdgeS005G007082P08LogH6 := by
  have hBridge1 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge8 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082P08LogH5_exact : hsum (q11EdgeS005G007082P08LogY ^ 2) 5 1 = q11EdgeS005G007082P08LogH5 := by
  have hBridge1 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge8 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1915358525800408153089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 101533180562459610577921 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH6)) = q11EdgeS005G007082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P08LogY ^ 2) 5 0 q11EdgeS005G007082P08LogH6 q11EdgeS005G007082P08LogH5 q11EdgeS005G007082P08LogH6_exact hBridge32
theorem q11EdgeS005G007082P08LogH4_exact : hsum (q11EdgeS005G007082P08LogY ^ 2) 4 2 = q11EdgeS005G007082P08LogH4 := by
  have hBridge1 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge8 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P08LogH4 = N3.frac (1134103212919259389734932) (10051784875683501447214179) := by simp only [q11EdgeS005G007082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1116864986187055716357131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1915358525800408153089 : Int) * (1 : Int) * (1116864986187055716357131 : Int) = (1915358525800408153089 : Int) * 101533180562459610577921 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH5) = N3.frac (1915358525800408153089) (1116864986187055716357131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1116864986187055716357131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10051784875683501447214179 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1116864986187055716357131 + (1915358525800408153089 : Int) * 9) * (10051784875683501447214179 : Int) = (1134103212919259389734932 : Int) * 9 * 1116864986187055716357131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH5)) = N3.frac (1134103212919259389734932) (10051784875683501447214179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10051784875683501447214179 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10051784875683501447214179 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1134103212919259389734932 : Int) * 10051784875683501447214179 = (1134103212919259389734932 : Int) * 10051784875683501447214179 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH5)) = q11EdgeS005G007082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P08LogY ^ 2) 4 1 q11EdgeS005G007082P08LogH5 q11EdgeS005G007082P08LogH4 q11EdgeS005G007082P08LogH5_exact hBridge32
theorem q11EdgeS005G007082P08LogH3_exact : hsum (q11EdgeS005G007082P08LogY ^ 2) 3 3 = q11EdgeS005G007082P08LogH3 := by
  have hBridge1 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge8 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P08LogH3 = N3.frac (16441193469266529456006297513247664346942294865) (113398854306419286917804001059291949631739504651) := by simp only [q11EdgeS005G007082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P08LogH4 = N3.frac (1134103212919259389734932) (10051784875683501447214179) := by simp only [q11EdgeS005G007082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10051784875683501447214179 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (113398854306419286917804001059291949631739504651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1915358525800408153089 : Int) * (1134103212919259389734932 : Int) * (113398854306419286917804001059291949631739504651 : Int) = (241357139778059896320011647634528685265222772 : Int) * 101533180562459610577921 * 10051784875683501447214179 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH4) = N3.frac (241357139778059896320011647634528685265222772) (113398854306419286917804001059291949631739504651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (113398854306419286917804001059291949631739504651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (113398854306419286917804001059291949631739504651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 113398854306419286917804001059291949631739504651 + (241357139778059896320011647634528685265222772 : Int) * 7) * (113398854306419286917804001059291949631739504651 : Int) = (16441193469266529456006297513247664346942294865 : Int) * 7 * 113398854306419286917804001059291949631739504651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH4)) = N3.frac (16441193469266529456006297513247664346942294865) (113398854306419286917804001059291949631739504651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113398854306419286917804001059291949631739504651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (113398854306419286917804001059291949631739504651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16441193469266529456006297513247664346942294865 : Int) * 113398854306419286917804001059291949631739504651 = (16441193469266529456006297513247664346942294865 : Int) * 113398854306419286917804001059291949631739504651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH4)) = q11EdgeS005G007082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P08LogY ^ 2) 3 2 q11EdgeS005G007082P08LogH4 q11EdgeS005G007082P08LogH3 q11EdgeS005G007082P08LogH4_exact hBridge32
theorem q11EdgeS005G007082P08LogH2_exact : hsum (q11EdgeS005G007082P08LogY ^ 2) 2 4 = q11EdgeS005G007082P08LogH2 := by
  have hBridge1 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge8 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P08LogH2 = N3.frac (11671200250298188237218229868764821555652414294450331159130941870350496) (57568731749348600236340153700797807007917419005178642053595861887052855) := by simp only [q11EdgeS005G007082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P08LogH3 = N3.frac (16441193469266529456006297513247664346942294865) (113398854306419286917804001059291949631739504651) := by simp only [q11EdgeS005G007082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (113398854306419286917804001059291949631739504651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11513746349869720047268030740159561401583483801035728410719172377410571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1915358525800408153089 : Int) * (16441193469266529456006297513247664346942294865 : Int) * (11513746349869720047268030740159561401583483801035728410719172377410571 : Int) = (31490780085693637990039825721052030813786098682920549682353898587985 : Int) * 101533180562459610577921 * 113398854306419286917804001059291949631739504651 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH3) = N3.frac (31490780085693637990039825721052030813786098682920549682353898587985) (11513746349869720047268030740159561401583483801035728410719172377410571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11513746349869720047268030740159561401583483801035728410719172377410571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (57568731749348600236340153700797807007917419005178642053595861887052855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11513746349869720047268030740159561401583483801035728410719172377410571 + (31490780085693637990039825721052030813786098682920549682353898587985 : Int) * 5) * (57568731749348600236340153700797807007917419005178642053595861887052855 : Int) = (11671200250298188237218229868764821555652414294450331159130941870350496 : Int) * 5 * 11513746349869720047268030740159561401583483801035728410719172377410571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH3)) = N3.frac (11671200250298188237218229868764821555652414294450331159130941870350496) (57568731749348600236340153700797807007917419005178642053595861887052855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57568731749348600236340153700797807007917419005178642053595861887052855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57568731749348600236340153700797807007917419005178642053595861887052855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11671200250298188237218229868764821555652414294450331159130941870350496 : Int) * 57568731749348600236340153700797807007917419005178642053595861887052855 = (11671200250298188237218229868764821555652414294450331159130941870350496 : Int) * 57568731749348600236340153700797807007917419005178642053595861887052855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH3)) = q11EdgeS005G007082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P08LogY ^ 2) 2 3 q11EdgeS005G007082P08LogH3 q11EdgeS005G007082P08LogH2 q11EdgeS005G007082P08LogH3_exact hBridge32
theorem q11EdgeS005G007082P08LogH1_exact : hsum (q11EdgeS005G007082P08LogY ^ 2) 1 5 = q11EdgeS005G007082P08LogH1 := by
  have hBridge1 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge8 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P08LogH1 = N3.frac (5912200034175610229154428949922922078117937472415776945651066291984789844067702949691388260887) (17535409306375238255243333493671558872850609743306475476395983972760752295272060910942069043365) := by simp only [q11EdgeS005G007082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P08LogH2 = N3.frac (11671200250298188237218229868764821555652414294450331159130941870350496) (57568731749348600236340153700797807007917419005178642053595861887052855) := by simp only [q11EdgeS005G007082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57568731749348600236340153700797807007917419005178642053595861887052855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5845136435458412751747777831223852957616869914435491825465327990920250765090686970314023014455 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1915358525800408153089 : Int) * (11671200250298188237218229868764821555652414294450331159130941870350496 : Int) * (5845136435458412751747777831223852957616869914435491825465327990920250765090686970314023014455 : Int) = (22354532905732492468883706233023040167022519326761706728579433688179692992338659792455082144 : Int) * 101533180562459610577921 * 57568731749348600236340153700797807007917419005178642053595861887052855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH2) = N3.frac (22354532905732492468883706233023040167022519326761706728579433688179692992338659792455082144) (5845136435458412751747777831223852957616869914435491825465327990920250765090686970314023014455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5845136435458412751747777831223852957616869914435491825465327990920250765090686970314023014455 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17535409306375238255243333493671558872850609743306475476395983972760752295272060910942069043365 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5845136435458412751747777831223852957616869914435491825465327990920250765090686970314023014455 + (22354532905732492468883706233023040167022519326761706728579433688179692992338659792455082144 : Int) * 3) * (17535409306375238255243333493671558872850609743306475476395983972760752295272060910942069043365 : Int) = (5912200034175610229154428949922922078117937472415776945651066291984789844067702949691388260887 : Int) * 3 * 5845136435458412751747777831223852957616869914435491825465327990920250765090686970314023014455 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH2)) = N3.frac (5912200034175610229154428949922922078117937472415776945651066291984789844067702949691388260887) (17535409306375238255243333493671558872850609743306475476395983972760752295272060910942069043365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17535409306375238255243333493671558872850609743306475476395983972760752295272060910942069043365 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17535409306375238255243333493671558872850609743306475476395983972760752295272060910942069043365 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5912200034175610229154428949922922078117937472415776945651066291984789844067702949691388260887 : Int) * 17535409306375238255243333493671558872850609743306475476395983972760752295272060910942069043365 = (5912200034175610229154428949922922078117937472415776945651066291984789844067702949691388260887 : Int) * 17535409306375238255243333493671558872850609743306475476395983972760752295272060910942069043365 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH2)) = q11EdgeS005G007082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P08LogY ^ 2) 1 4 q11EdgeS005G007082P08LogH2 q11EdgeS005G007082P08LogH1 q11EdgeS005G007082P08LogH2_exact hBridge32
theorem q11EdgeS005G007082P08LogH0_exact : hsum (q11EdgeS005G007082P08LogY ^ 2) 0 6 = q11EdgeS005G007082P08LogH0 := by
  have hBridge1 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge8 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P08LogH0 = N3.frac (597249954027509140870103663252953942336623089037101880126775420259656762103452555677956365966221317402934150209158036) (593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055) := by simp only [q11EdgeS005G007082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P08LogH1 = N3.frac (5912200034175610229154428949922922078117937472415776945651066291984789844067702949691388260887) (17535409306375238255243333493671558872850609743306475476395983972760752295272060910942069043365) := by simp only [q11EdgeS005G007082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17535409306375238255243333493671558872850609743306475476395983972760752295272060910942069043365 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1915358525800408153089 : Int) * (5912200034175610229154428949922922078117937472415776945651066291984789844067702949691388260887 : Int) * (593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 : Int) = (3774660913898573169845120631649566477735395740886983610256509468622253966526514921676360348537333690699993122309981 : Int) * 101533180562459610577921 * 17535409306375238255243333493671558872850609743306475476395983972760752295272060910942069043365 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH1) = N3.frac (3774660913898573169845120631649566477735395740886983610256509468622253966526514921676360348537333690699993122309981) (593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 + (3774660913898573169845120631649566477735395740886983610256509468622253966526514921676360348537333690699993122309981 : Int) * 1) * (593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 : Int) = (597249954027509140870103663252953942336623089037101880126775420259656762103452555677956365966221317402934150209158036 : Int) * 1 * 593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH1)) = N3.frac (597249954027509140870103663252953942336623089037101880126775420259656762103452555677956365966221317402934150209158036) (593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (597249954027509140870103663252953942336623089037101880126775420259656762103452555677956365966221317402934150209158036 : Int) * 593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 = (597249954027509140870103663252953942336623089037101880126775420259656762103452555677956365966221317402934150209158036 : Int) * 593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P08LogY ^ 2) * q11EdgeS005G007082P08LogH1)) = q11EdgeS005G007082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P08LogY ^ 2) 0 5 q11EdgeS005G007082P08LogH1 q11EdgeS005G007082P08LogH0 q11EdgeS005G007082P08LogH1_exact hBridge32
theorem q11EdgeS005G007082P08LogP0_exact : (q11EdgeS005G007082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P08LogP0 := by
  have hBridge1 : q11EdgeS005G007082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082P08LogP1_exact : (q11EdgeS005G007082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P08LogP1 := by
  have hBridge1 : q11EdgeS005G007082P08LogP1 = N3.frac (1915358525800408153089) (101533180562459610577921) := by simp only [q11EdgeS005G007082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge10 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1915358525800408153089 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 1 * 101533180562459610577921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P08LogP0 * (q11EdgeS005G007082P08LogY ^ 2)) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1915358525800408153089 : Int) * 101533180562459610577921 = (1915358525800408153089 : Int) * 101533180562459610577921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P08LogP0 * (q11EdgeS005G007082P08LogY ^ 2)) = q11EdgeS005G007082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P08LogY ^ 2) 0 q11EdgeS005G007082P08LogP0 q11EdgeS005G007082P08LogP1 q11EdgeS005G007082P08LogP0_exact hBridge19
theorem q11EdgeS005G007082P08LogP2_exact : (q11EdgeS005G007082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P08LogP2 := by
  have hBridge1 : q11EdgeS005G007082P08LogP2 = N3.frac (3668598282356312784637695678981344060241921) (10308986755129026083436727369026540875612682241) := by simp only [q11EdgeS005G007082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P08LogP1 = N3.frac (1915358525800408153089) (101533180562459610577921) := by simp only [q11EdgeS005G007082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge10 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge9.trans hBridge8
  have hInt11 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10308986755129026083436727369026540875612682241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1915358525800408153089 : Int) * (1915358525800408153089 : Int) * (10308986755129026083436727369026540875612682241 : Int) = (3668598282356312784637695678981344060241921 : Int) * 101533180562459610577921 * 101533180562459610577921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P08LogP1 * (q11EdgeS005G007082P08LogY ^ 2)) = N3.frac (3668598282356312784637695678981344060241921) (10308986755129026083436727369026540875612682241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10308986755129026083436727369026540875612682241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10308986755129026083436727369026540875612682241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3668598282356312784637695678981344060241921 : Int) * 10308986755129026083436727369026540875612682241 = (3668598282356312784637695678981344060241921 : Int) * 10308986755129026083436727369026540875612682241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P08LogP1 * (q11EdgeS005G007082P08LogY ^ 2)) = q11EdgeS005G007082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P08LogY ^ 2) 1 q11EdgeS005G007082P08LogP1 q11EdgeS005G007082P08LogP2 q11EdgeS005G007082P08LogP1_exact hBridge19
theorem q11EdgeS005G007082P08LogP3_exact : (q11EdgeS005G007082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P08LogP3 := by
  have hBridge1 : q11EdgeS005G007082P08LogP3 = N3.frac (7026680997847896755228593506064437272164770385871621342143443969) (1046704213624520004297093703650869218325771254639611673701742943400961) := by simp only [q11EdgeS005G007082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P08LogP2 = N3.frac (3668598282356312784637695678981344060241921) (10308986755129026083436727369026540875612682241) := by simp only [q11EdgeS005G007082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge10 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge9.trans hBridge8
  have hInt11 : (10308986755129026083436727369026540875612682241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1046704213624520004297093703650869218325771254639611673701742943400961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3668598282356312784637695678981344060241921 : Int) * (1915358525800408153089 : Int) * (1046704213624520004297093703650869218325771254639611673701742943400961 : Int) = (7026680997847896755228593506064437272164770385871621342143443969 : Int) * 10308986755129026083436727369026540875612682241 * 101533180562459610577921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P08LogP2 * (q11EdgeS005G007082P08LogY ^ 2)) = N3.frac (7026680997847896755228593506064437272164770385871621342143443969) (1046704213624520004297093703650869218325771254639611673701742943400961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1046704213624520004297093703650869218325771254639611673701742943400961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1046704213624520004297093703650869218325771254639611673701742943400961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7026680997847896755228593506064437272164770385871621342143443969 : Int) * 1046704213624520004297093703650869218325771254639611673701742943400961 = (7026680997847896755228593506064437272164770385871621342143443969 : Int) * 1046704213624520004297093703650869218325771254639611673701742943400961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P08LogP2 * (q11EdgeS005G007082P08LogY ^ 2)) = q11EdgeS005G007082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P08LogY ^ 2) 2 q11EdgeS005G007082P08LogP2 q11EdgeS005G007082P08LogP3 q11EdgeS005G007082P08LogP2_exact hBridge19
theorem q11EdgeS005G007082P08LogP4_exact : (q11EdgeS005G007082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P08LogP4 := by
  have hBridge1 : q11EdgeS005G007082P08LogP4 = N3.frac (13458613357307688463279931521195833560760713521284246586693653476806975072737045770241) (106275207917425686395414142385888235593033998444281669553915054380368195728921581278436782081) := by simp only [q11EdgeS005G007082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P08LogP3 = N3.frac (7026680997847896755228593506064437272164770385871621342143443969) (1046704213624520004297093703650869218325771254639611673701742943400961) := by simp only [q11EdgeS005G007082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge10 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge9.trans hBridge8
  have hInt11 : (1046704213624520004297093703650869218325771254639611673701742943400961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (106275207917425686395414142385888235593033998444281669553915054380368195728921581278436782081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7026680997847896755228593506064437272164770385871621342143443969 : Int) * (1915358525800408153089 : Int) * (106275207917425686395414142385888235593033998444281669553915054380368195728921581278436782081 : Int) = (13458613357307688463279931521195833560760713521284246586693653476806975072737045770241 : Int) * 1046704213624520004297093703650869218325771254639611673701742943400961 * 101533180562459610577921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P08LogP3 * (q11EdgeS005G007082P08LogY ^ 2)) = N3.frac (13458613357307688463279931521195833560760713521284246586693653476806975072737045770241) (106275207917425686395414142385888235593033998444281669553915054380368195728921581278436782081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106275207917425686395414142385888235593033998444281669553915054380368195728921581278436782081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (106275207917425686395414142385888235593033998444281669553915054380368195728921581278436782081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13458613357307688463279931521195833560760713521284246586693653476806975072737045770241 : Int) * 106275207917425686395414142385888235593033998444281669553915054380368195728921581278436782081 = (13458613357307688463279931521195833560760713521284246586693653476806975072737045770241 : Int) * 106275207917425686395414142385888235593033998444281669553915054380368195728921581278436782081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P08LogP3 * (q11EdgeS005G007082P08LogY ^ 2)) = q11EdgeS005G007082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P08LogY ^ 2) 3 q11EdgeS005G007082P08LogP3 q11EdgeS005G007082P08LogP4 q11EdgeS005G007082P08LogP3_exact hBridge19
theorem q11EdgeS005G007082P08LogP5_exact : (q11EdgeS005G007082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P08LogP5 := by
  have hBridge1 : q11EdgeS005G007082P08LogP5 = N3.frac (25778069839370536006648958864932340589162889525124875819466794252044448987438230114268610895633658248424449) (10790459874792919412731973502205534106525230787203907209391252923473354693398655286477818283957890612949711947033601) := by simp only [q11EdgeS005G007082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P08LogP4 = N3.frac (13458613357307688463279931521195833560760713521284246586693653476806975072737045770241) (106275207917425686395414142385888235593033998444281669553915054380368195728921581278436782081) := by simp only [q11EdgeS005G007082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge10 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge9.trans hBridge8
  have hInt11 : (106275207917425686395414142385888235593033998444281669553915054380368195728921581278436782081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10790459874792919412731973502205534106525230787203907209391252923473354693398655286477818283957890612949711947033601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13458613357307688463279931521195833560760713521284246586693653476806975072737045770241 : Int) * (1915358525800408153089 : Int) * (10790459874792919412731973502205534106525230787203907209391252923473354693398655286477818283957890612949711947033601 : Int) = (25778069839370536006648958864932340589162889525124875819466794252044448987438230114268610895633658248424449 : Int) * 106275207917425686395414142385888235593033998444281669553915054380368195728921581278436782081 * 101533180562459610577921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P08LogP4 * (q11EdgeS005G007082P08LogY ^ 2)) = N3.frac (25778069839370536006648958864932340589162889525124875819466794252044448987438230114268610895633658248424449) (10790459874792919412731973502205534106525230787203907209391252923473354693398655286477818283957890612949711947033601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10790459874792919412731973502205534106525230787203907209391252923473354693398655286477818283957890612949711947033601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10790459874792919412731973502205534106525230787203907209391252923473354693398655286477818283957890612949711947033601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25778069839370536006648958864932340589162889525124875819466794252044448987438230114268610895633658248424449 : Int) * 10790459874792919412731973502205534106525230787203907209391252923473354693398655286477818283957890612949711947033601 = (25778069839370536006648958864932340589162889525124875819466794252044448987438230114268610895633658248424449 : Int) * 10790459874792919412731973502205534106525230787203907209391252923473354693398655286477818283957890612949711947033601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P08LogP4 * (q11EdgeS005G007082P08LogY ^ 2)) = q11EdgeS005G007082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P08LogY ^ 2) 4 q11EdgeS005G007082P08LogP4 q11EdgeS005G007082P08LogP5 q11EdgeS005G007082P08LogP4_exact hBridge19
theorem q11EdgeS005G007082P08LogP6_exact : (q11EdgeS005G007082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P08LogP6 := by
  have hBridge1 : q11EdgeS005G007082P08LogP6 = N3.frac (49374245845516714044484365667728348684701891605498911123765831441824226227059890536646217946092532876076054743543748968242472961) (1095589710819324808591117402301518521940299143824720247502290314746608062395475685987225734552783827487305065131897108648550353497215723521) := by simp only [q11EdgeS005G007082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P08LogP5 = N3.frac (25778069839370536006648958864932340589162889525124875819466794252044448987438230114268610895633658248424449) (10790459874792919412731973502205534106525230787203907209391252923473354693398655286477818283957890612949711947033601) := by simp only [q11EdgeS005G007082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge10 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge9.trans hBridge8
  have hInt11 : (10790459874792919412731973502205534106525230787203907209391252923473354693398655286477818283957890612949711947033601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1095589710819324808591117402301518521940299143824720247502290314746608062395475685987225734552783827487305065131897108648550353497215723521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25778069839370536006648958864932340589162889525124875819466794252044448987438230114268610895633658248424449 : Int) * (1915358525800408153089 : Int) * (1095589710819324808591117402301518521940299143824720247502290314746608062395475685987225734552783827487305065131897108648550353497215723521 : Int) = (49374245845516714044484365667728348684701891605498911123765831441824226227059890536646217946092532876076054743543748968242472961 : Int) * 10790459874792919412731973502205534106525230787203907209391252923473354693398655286477818283957890612949711947033601 * 101533180562459610577921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P08LogP5 * (q11EdgeS005G007082P08LogY ^ 2)) = N3.frac (49374245845516714044484365667728348684701891605498911123765831441824226227059890536646217946092532876076054743543748968242472961) (1095589710819324808591117402301518521940299143824720247502290314746608062395475685987225734552783827487305065131897108648550353497215723521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1095589710819324808591117402301518521940299143824720247502290314746608062395475685987225734552783827487305065131897108648550353497215723521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1095589710819324808591117402301518521940299143824720247502290314746608062395475685987225734552783827487305065131897108648550353497215723521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49374245845516714044484365667728348684701891605498911123765831441824226227059890536646217946092532876076054743543748968242472961 : Int) * 1095589710819324808591117402301518521940299143824720247502290314746608062395475685987225734552783827487305065131897108648550353497215723521 = (49374245845516714044484365667728348684701891605498911123765831441824226227059890536646217946092532876076054743543748968242472961 : Int) * 1095589710819324808591117402301518521940299143824720247502290314746608062395475685987225734552783827487305065131897108648550353497215723521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P08LogP5 * (q11EdgeS005G007082P08LogY ^ 2)) = q11EdgeS005G007082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P08LogY ^ 2) 5 q11EdgeS005G007082P08LogP5 q11EdgeS005G007082P08LogP6 q11EdgeS005G007082P08LogP5_exact hBridge19
def q11EdgeS005G007082P08LogPositive : QI := ⟨((303951539751 : Rat) / 1099511627776), ((303951539781 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P08LogPositive_exact : logPos q11EdgeS005G007082P08LogArgument q11EdgeS005G007082P08LogK = q11EdgeS005G007082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082P08LogArgument q11EdgeS005G007082P08LogK q11EdgeS005G007082P08LogDown q11EdgeS005G007082P08LogUp q11EdgeS005G007082P08LogY q11EdgeS005G007082P08LogH0 q11EdgeS005G007082P08LogP6 q11EdgeS005G007082P08LogPositive
    q11EdgeS005G007082P08LogDown_exact q11EdgeS005G007082P08LogUp_exact q11EdgeS005G007082P08LogY_exact q11EdgeS005G007082P08LogH0_exact q11EdgeS005G007082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P08LogDown = N3.frac (181203762689) (137438953472) := by simp only [q11EdgeS005G007082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P08LogUp = N3.frac (1449630101513) (1099511627776) := by simp only [q11EdgeS005G007082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P08LogY = N3.frac (43764809217) (318642716161) := by simp only [q11EdgeS005G007082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082P08LogH0 = N3.frac (597249954027509140870103663252953942336623089037101880126775420259656762103452555677956365966221317402934150209158036) (593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055) := by simp only [q11EdgeS005G007082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P08LogP6 = N3.frac (49374245845516714044484365667728348684701891605498911123765831441824226227059890536646217946092532876076054743543748968242472961) (1095589710819324808591117402301518521940299143824720247502290314746608062395475685987225734552783827487305065131897108648550353497215723521) := by simp only [q11EdgeS005G007082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (181203762689 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (318642716161 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 318642716161 ≤ (43764809217 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G007082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43764809217 : Int) * (597249954027509140870103663252953942336623089037101880126775420259656762103452555677956365966221317402934150209158036 : Int) * (189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855 : Int) = (26138530292875958319903664201278342898050328683745968018340330041068874795361556716256830448962307822537814999917822091742417812 : Int) * 318642716161 * 593475293113610567700258542621304375858887693296214896516518910791034508136926040756280005617683983712234157086848055 := by decide +kernel
  have hBridge21 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogH0) = N3.frac (26138530292875958319903664201278342898050328683745968018340330041068874795361556716256830448962307822537814999917822091742417812) (189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (26138530292875958319903664201278342898050328683745968018340330041068874795361556716256830448962307822537814999917822091742417812 : Int) * (189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855 : Int) = (52277060585751916639807328402556685796100657367491936036680660082137749590723113432513660897924615645075629999835644183484835624 : Int) * 1 * 189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogH0)) = N3.frac (52277060585751916639807328402556685796100657367491936036680660082137749590723113432513660897924615645075629999835644183484835624) (189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1095589710819324808591117402301518521940299143824720247502290314746608062395475685987225734552783827487305065131897108648550353497215723521 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (349101681253514185737565076727390414525906991073171649760101961959222785463395736740604334806937427414428537699640708418556608593529523493688254522881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43764809217 : Int) * (49374245845516714044484365667728348684701891605498911123765831441824226227059890536646217946092532876076054743543748968242472961 : Int) * (349101681253514185737565076727390414525906991073171649760101961959222785463395736740604334806937427414428537699640708418556608593529523493688254522881 : Int) = (2160854449662293844941602714587395993968431172633673673432850687634817295275923832169225475435341291949768839433240036088072420934446081537 : Int) * 318642716161 * 1095589710819324808591117402301518521940299143824720247502290314746608062395475685987225734552783827487305065131897108648550353497215723521 := by decide +kernel
  have hBridge31 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogP6) = N3.frac (2160854449662293844941602714587395993968431172633673673432850687634817295275923832169225475435341291949768839433240036088072420934446081537) (349101681253514185737565076727390414525906991073171649760101961959222785463395736740604334806937427414428537699640708418556608593529523493688254522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (318642716161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (43764809217 : Int) * (43764809217 : Int) * (101533180562459610577921 : Int) = (1915358525800408153089 : Int) * 318642716161 * 318642716161 := by decide +kernel
  have hBridge36 : (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) = N3.frac (1915358525800408153089) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G007082P08LogY ^ 2) = (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogY) := pow_two q11EdgeS005G007082P08LogY
  have hBridge38 : (q11EdgeS005G007082P08LogY ^ 2) = N3.frac (1915358525800408153089) (101533180562459610577921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 101533180562459610577921 - (1915358525800408153089 : Int) * 1) * (101533180562459610577921 : Int) = (99617822036659202424832 : Int) * 1 * 101533180562459610577921 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G007082P08LogY ^ 2)) = N3.frac (99617822036659202424832) (101533180562459610577921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (349101681253514185737565076727390414525906991073171649760101961959222785463395736740604334806937427414428537699640708418556608593529523493688254522881 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (101533180562459610577921 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (342516101270142718785417985602631105198075287107780096118579229370114738266044030329523057535494584849660898361570756485873086952266667597096552497152 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (99617822036659202424832 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2160854449662293844941602714587395993968431172633673673432850687634817295275923832169225475435341291949768839433240036088072420934446081537 : Int) * 101533180562459610577921 * (342516101270142718785417985602631105198075287107780096118579229370114738266044030329523057535494584849660898361570756485873086952266667597096552497152 : Int) = (2160854449662293844941602714587395993968431172633673673432850687634817295275923832169225475435341291949768839433240036088072420934446081537 : Int) * 349101681253514185737565076727390414525906991073171649760101961959222785463395736740604334806937427414428537699640708418556608593529523493688254522881 * (99617822036659202424832 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogP6) / ((1 : Rat) - (q11EdgeS005G007082P08LogY ^ 2))) = N3.frac (2160854449662293844941602714587395993968431172633673673432850687634817295275923832169225475435341291949768839433240036088072420934446081537) (342516101270142718785417985602631105198075287107780096118579229370114738266044030329523057535494584849660898361570756485873086952266667597096552497152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (342516101270142718785417985602631105198075287107780096118579229370114738266044030329523057535494584849660898361570756485873086952266667597096552497152 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (171258050635071359392708992801315552599037643553890048059289614685057369133022015164761528767747292424830449180785378242936543476133333798548276248576 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2160854449662293844941602714587395993968431172633673673432850687634817295275923832169225475435341291949768839433240036088072420934446081537 : Int) * (171258050635071359392708992801315552599037643553890048059289614685057369133022015164761528767747292424830449180785378242936543476133333798548276248576 : Int) = (2160854449662293844941602714587395993968431172633673673432850687634817295275923832169225475435341291949768839433240036088072420934446081537 : Int) * 1 * 342516101270142718785417985602631105198075287107780096118579229370114738266044030329523057535494584849660898361570756485873086952266667597096552497152 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogP6) / ((1 : Rat) - (q11EdgeS005G007082P08LogY ^ 2)))) = N3.frac (2160854449662293844941602714587395993968431172633673673432850687634817295275923832169225475435341291949768839433240036088072420934446081537) (171258050635071359392708992801315552599037643553890048059289614685057369133022015164761528767747292424830449180785378242936543476133333798548276248576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G007082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G007082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G007082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G007082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1449630101513 : Int) * 137438953472 - (181203762689 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge70 : (q11EdgeS005G007082P08LogUp - q11EdgeS005G007082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1449630101512 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (181203762689 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 137438953472 * (1449630101512 : Int) = (1 : Int) * 1099511627776 * (181203762689 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G007082P08LogUp - q11EdgeS005G007082P08LogDown) / q11EdgeS005G007082P08LogDown) = N3.frac (1) (1449630101512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (171258050635071359392708992801315552599037643553890048059289614685057369133022015164761528767747292424830449180785378242936543476133333798548276248576 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((52277060585751916639807328402556685796100657367491936036680660082137749590723113432513660897924615645075629999835644183484835624 : Int) * 171258050635071359392708992801315552599037643553890048059289614685057369133022015164761528767747292424830449180785378242936543476133333798548276248576 - (2160854449662293844941602714587395993968431172633673673432850687634817295275923832169225475435341291949768839433240036088072420934446081537 : Int) * 189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855) * (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) = (2603863458896695762354299134454938157426779910673009796222222475056690020174470300406041818938356558414917598019655399179038090966937502266226333423049 : Int) * 189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855 * 171258050635071359392708992801315552599037643553890048059289614685057369133022015164761528767747292424830449180785378242936543476133333798548276248576 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogP6) / ((1 : Rat) - (q11EdgeS005G007082P08LogY ^ 2))))) = N3.frac (2603863458896695762354299134454938157426779910673009796222222475056690020174470300406041818938356558414917598019655399179038090966937502266226333423049) (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G007082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2603863458896695762354299134454938157426779910673009796222222475056690020174470300406041818938356558414917598019655399179038090966937502266226333423049 : Int) * 1 + (0 : Int) * 9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680) * (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) = (2603863458896695762354299134454938157426779910673009796222222475056690020174470300406041818938356558414917598019655399179038090966937502266226333423049 : Int) * 9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogP6) / ((1 : Rat) - (q11EdgeS005G007082P08LogY ^ 2))))) + ((q11EdgeS005G007082P08LogK : Rat) * L2.lo)) = N3.frac (2603863458896695762354299134454938157426779910673009796222222475056690020174470300406041818938356558414917598019655399179038090966937502266226333423049) (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (171258050635071359392708992801315552599037643553890048059289614685057369133022015164761528767747292424830449180785378242936543476133333798548276248576 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((52277060585751916639807328402556685796100657367491936036680660082137749590723113432513660897924615645075629999835644183484835624 : Int) * 171258050635071359392708992801315552599037643553890048059289614685057369133022015164761528767747292424830449180785378242936543476133333798548276248576 + (2160854449662293844941602714587395993968431172633673673432850687634817295275923832169225475435341291949768839433240036088072420934446081537 : Int) * 189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855) * (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) = (2603863459134389751817151457398514456031393470009537225211926579134303595814300202886393440476971360712805140134129971516694494936625468569015402392119 : Int) * 189106579372166490049603557322795811148390811844161825766373122938976488759830769327752847608275163104213175619793611415499916855 * 171258050635071359392708992801315552599037643553890048059289614685057369133022015164761528767747292424830449180785378242936543476133333798548276248576 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogP6) / ((1 : Rat) - (q11EdgeS005G007082P08LogY ^ 2))))) = N3.frac (2603863459134389751817151457398514456031393470009537225211926579134303595814300202886393440476971360712805140134129971516694494936625468569015402392119) (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1449630101512 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2603863459134389751817151457398514456031393470009537225211926579134303595814300202886393440476971360712805140134129971516694494936625468569015402392119 : Int) * 1449630101512 + (1 : Int) * 9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680) * (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) = (2603863459140887404408046523697955709603126824602882271131107095055889377410750534269884518499029107797992449290143262949489039667019903852078955784759 : Int) * 9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 * 1449630101512 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogP6) / ((1 : Rat) - (q11EdgeS005G007082P08LogY ^ 2))))) + ((q11EdgeS005G007082P08LogUp - q11EdgeS005G007082P08LogDown) / q11EdgeS005G007082P08LogDown)) = N3.frac (2603863459140887404408046523697955709603126824602882271131107095055889377410750534269884518499029107797992449290143262949489039667019903852078955784759) (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G007082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2603863459140887404408046523697955709603126824602882271131107095055889377410750534269884518499029107797992449290143262949489039667019903852078955784759 : Int) * 1 + (0 : Int) * 9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680) * (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Int) = (2603863459140887404408046523697955709603126824602882271131107095055889377410750534269884518499029107797992449290143262949489039667019903852078955784759 : Int) * 9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogP6) / ((1 : Rat) - (q11EdgeS005G007082P08LogY ^ 2))))) + ((q11EdgeS005G007082P08LogUp - q11EdgeS005G007082P08LogDown) / q11EdgeS005G007082P08LogDown)) + ((q11EdgeS005G007082P08LogK : Rat) * L2.hi)) = N3.frac (2603863459140887404408046523697955709603126824602882271131107095055889377410750534269884518499029107797992449290143262949489039667019903852078955784759) (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Nat) := by decide +kernel
  have hInt113 : (303951539751 : Int) * 9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 ≤ (2603863458896695762354299134454938157426779910673009796222222475056690020174470300406041818938356558414917598019655399179038090966937502266226333423049 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2603863458896695762354299134454938157426779910673009796222222475056690020174470300406041818938356558414917598019655399179038090966937502266226333423049 : Int) * 1099511627776 < ((303951539751 : Int)+1) * 9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogP6) / ((1 : Rat) - (q11EdgeS005G007082P08LogY ^ 2))))) + ((q11EdgeS005G007082P08LogK : Rat) * L2.lo))) = N3.frac (303951539751) 1099511627776 := root129_rdn_cert (303951539751 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 : Nat) := by decide +kernel
  have hInt117 : ((303951539781 : Int)-1) * 9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 < (2603863459140887404408046523697955709603126824602882271131107095055889377410750534269884518499029107797992449290143262949489039667019903852078955784759 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2603863459140887404408046523697955709603126824602882271131107095055889377410750534269884518499029107797992449290143262949489039667019903852078955784759 : Int) * 1099511627776 ≤ (303951539781 : Int) * 9419192784928924766598994604072355392947070395463952643260928807678155302316210834061884082226101083365674704943195803361509891187333358920155193671680 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogP6) / ((1 : Rat) - (q11EdgeS005G007082P08LogY ^ 2))))) + ((q11EdgeS005G007082P08LogUp - q11EdgeS005G007082P08LogDown) / q11EdgeS005G007082P08LogDown)) + ((q11EdgeS005G007082P08LogK : Rat) * L2.hi))) = N3.frac (303951539781) 1099511627776 := root129_rup_cert (303951539781 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G007082P08LogPositive.lo = N3.frac (303951539751) (1099511627776) := by simp only [q11EdgeS005G007082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G007082P08LogPositive.hi = N3.frac (303951539781) (1099511627776) := by simp only [q11EdgeS005G007082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (303951539751 : Int) * 1099511627776 = (303951539751 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogP6) / ((1 : Rat) - (q11EdgeS005G007082P08LogY ^ 2))))) + ((q11EdgeS005G007082P08LogK : Rat) * L2.lo))) = q11EdgeS005G007082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (303951539781 : Int) * 1099511627776 = (303951539781 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P08LogY * q11EdgeS005G007082P08LogP6) / ((1 : Rat) - (q11EdgeS005G007082P08LogY ^ 2))))) + ((q11EdgeS005G007082P08LogUp - q11EdgeS005G007082P08LogDown) / q11EdgeS005G007082P08LogDown)) + ((q11EdgeS005G007082P08LogK : Rat) * L2.hi))) = q11EdgeS005G007082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G007082P08LogValue : QI := ⟨((303951539751 : Rat) / 1099511627776), ((303951539781 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P08LogValue_exact : logI q11EdgeS005G007082P08LogArgument = q11EdgeS005G007082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082P08LogArgument q11EdgeS005G007082P08LogK q11EdgeS005G007082P08LogPositive q11EdgeS005G007082P08LogValue q11EdgeS005G007082P08LogK_exact q11EdgeS005G007082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P08LogArgument = N3.frac (20096409684634366776742376968212244481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15242671976633564975087412762025000000 < (20096409684634366776742376968212244481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P08LogPositive.lo = N3.frac (303951539751) (1099511627776) := by simp only [q11EdgeS005G007082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082P08LogPositive.hi = N3.frac (303951539781) (1099511627776) := by simp only [q11EdgeS005G007082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082P08LogValue.lo = N3.frac (303951539751) (1099511627776) := by simp only [q11EdgeS005G007082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082P08LogValue.hi = N3.frac (303951539781) (1099511627776) := by simp only [q11EdgeS005G007082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (303951539751 : Int) * 1099511627776 = (303951539751 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P08LogPositive.lo = q11EdgeS005G007082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (303951539781 : Int) * 1099511627776 = (303951539781 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082P08LogPositive.hi = q11EdgeS005G007082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082P08AtanMagnitude : Rat := ((353441892443255809 : Rat) / 4468947137000000000)
def q11EdgeS005G007082P08AtanReduced : Rat := ((353441892443255809 : Rat) / 4468947137000000000)
def q11EdgeS005G007082P08AtanRatio : Rat := ((353441892443255809 : Rat) / 4468947137000000000)
def q11EdgeS005G007082P08AtanDown : Rat := ((86958618791 : Rat) / 1099511627776)
def q11EdgeS005G007082P08AtanUp : Rat := ((10869827349 : Rat) / 137438953472)
def q11EdgeS005G007082P08AtanIndex : Nat := 0
theorem q11EdgeS005G007082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082P08AtanArgument = q11EdgeS005G007082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082P08AtanArgument = N3.frac (-353441892443255809) (4468947137000000000) := by simp only [q11EdgeS005G007082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-353441892443255809 : Int) * 1 < (0 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G007082P08AtanArgument) = N3.frac (353441892443255809) (4468947137000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-353441892443255809) (4468947137000000000))
  have hBridge8 : q11EdgeS005G007082P08AtanMagnitude = N3.frac (353441892443255809) (4468947137000000000) := by simp only [q11EdgeS005G007082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (353441892443255809 : Int) * 4468947137000000000 = (353441892443255809 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G007082P08AtanArgument) = q11EdgeS005G007082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G007082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082P08AtanMagnitude = q11EdgeS005G007082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G007082P08AtanMagnitude = N3.frac (353441892443255809) (4468947137000000000) := by simp only [q11EdgeS005G007082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (353441892443255809 : Int) * 1 ≤ (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P08AtanReduced = N3.frac (353441892443255809) (4468947137000000000) := by simp only [q11EdgeS005G007082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (353441892443255809 : Int) * 4468947137000000000 = (353441892443255809 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P08AtanMagnitude = q11EdgeS005G007082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P08AtanIndex_exact : atIdx q11EdgeS005G007082P08AtanReduced = q11EdgeS005G007082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G007082P08AtanReduced = N3.frac (353441892443255809) (4468947137000000000) := by simp only [q11EdgeS005G007082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (353441892443255809 : Int) * 8 < (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G007082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G007082P08AtanIndex]
theorem q11EdgeS005G007082P08AtanRatio_exact : (q11EdgeS005G007082P08AtanReduced - (q11EdgeS005G007082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082P08AtanReduced * ((q11EdgeS005G007082P08AtanIndex : Rat) / 4)) = q11EdgeS005G007082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G007082P08AtanReduced = N3.frac (353441892443255809) (4468947137000000000) := by simp only [q11EdgeS005G007082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G007082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G007082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G007082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((353441892443255809 : Int) * 1 - (0 : Int) * 4468947137000000000) * (4468947137000000000 : Int) = (353441892443255809 : Int) * 4468947137000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082P08AtanReduced - ((q11EdgeS005G007082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (353441892443255809) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (353441892443255809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4468947137000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P08AtanReduced * ((q11EdgeS005G007082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082P08AtanReduced * ((q11EdgeS005G007082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (353441892443255809 : Int) * 1 * (4468947137000000000 : Int) = (353441892443255809 : Int) * 4468947137000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082P08AtanReduced - ((q11EdgeS005G007082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P08AtanReduced * ((q11EdgeS005G007082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (353441892443255809) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082P08AtanRatio = N3.frac (353441892443255809) (4468947137000000000) := by simp only [q11EdgeS005G007082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (353441892443255809 : Int) * 4468947137000000000 = (353441892443255809 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082P08AtanReduced - ((q11EdgeS005G007082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P08AtanReduced * ((q11EdgeS005G007082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082P08AtanDown_exact : rdn q11EdgeS005G007082P08AtanRatio = q11EdgeS005G007082P08AtanDown := by
  have hBridge1 : q11EdgeS005G007082P08AtanRatio = N3.frac (353441892443255809) (4468947137000000000) := by simp only [q11EdgeS005G007082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4468947137000000000 : Nat) := by decide +kernel
  have hInt3 : (86958618791 : Int) * 4468947137000000000 ≤ (353441892443255809 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (353441892443255809 : Int) * 1099511627776 < ((86958618791 : Int)+1) * 4468947137000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082P08AtanRatio) = N3.frac (86958618791) 1099511627776 := root129_rdn_cert (86958618791 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (86958618791 : Int) * 1099511627776 = (86958618791 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082P08AtanRatio) = q11EdgeS005G007082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082P08AtanUp_exact : rup q11EdgeS005G007082P08AtanRatio = q11EdgeS005G007082P08AtanUp := by
  have hBridge1 : q11EdgeS005G007082P08AtanRatio = N3.frac (353441892443255809) (4468947137000000000) := by simp only [q11EdgeS005G007082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4468947137000000000 : Nat) := by decide +kernel
  have hInt3 : ((86958618792 : Int)-1) * 4468947137000000000 < (353441892443255809 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (353441892443255809 : Int) * 1099511627776 ≤ (86958618792 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082P08AtanRatio) = N3.frac (86958618792) 1099511627776 := root129_rup_cert (86958618792 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P08AtanUp = N3.frac (10869827349) (137438953472) := by simp only [q11EdgeS005G007082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (86958618792 : Int) * 137438953472 = (10869827349 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082P08AtanRatio) = q11EdgeS005G007082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082P08AtanH0 : Rat := ((811719097654510538686576944244339821768993873814770878607852871753489128989428276098467973519090371657614790133180797018303 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G007082P08AtanH1 : Rat := ((223440666780670265754242753326677568380796370163683275688824602091128665967014260330484603587069777 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G007082P08AtanH2 : Rat := ((110816450828201756217108366214169903147856986357039220113809148273569320863 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G007082P08AtanH3 : Rat := ((13089850627709583486581396716591367710775296788605 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G007082P08AtanH4 : Rat := ((1202738891211143163368437 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G007082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P08AtanP1 : Rat := ((7561801382038458301681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G007082P08AtanP2 : Rat := ((57180840141398738001602996487252186807425761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G007082P08AtanP3 : Rat := ((432390156007349130434108404416023058683414615263168650167549004241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G007082P08AtanP4 : Rat := ((3269648479276197247736764479762226027605400705597126118481042078978442811863451526429121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G007082P08AtanP5 : Rat := ((24724432389370691835247288885550434189780429913965882152318984275130490468709622129795987247426553080081652401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G007082P08AtanP6 : Rat := ((186961247012059719309790971130848136872179562079792461341036006567473188147622711885876209484299692841002554967969158122150635986081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G007082P08AtanH6_exact : hsum (-q11EdgeS005G007082P08AtanDown ^ 2) 6 0 = q11EdgeS005G007082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge8 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (-7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082P08AtanH5_exact : hsum (-q11EdgeS005G007082P08AtanDown ^ 2) 5 1 = q11EdgeS005G007082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge8 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (-7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7561801382038458301681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH6)) = q11EdgeS005G007082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P08AtanDown ^ 2) 5 0 q11EdgeS005G007082P08AtanH6 q11EdgeS005G007082P08AtanH5 q11EdgeS005G007082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_de925257dbceaab2 : q11EdgeS005G007082P08AtanH4 = N3.frac (1202738891211143163368437) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanH4_exact : hsum (-q11EdgeS005G007082P08AtanDown ^ 2) 4 2 = q11EdgeS005G007082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge8 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (-7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P08AtanH4 = N3.frac (1202738891211143163368437) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de925257dbceaab2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7561801382038458301681 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-687436489276223481971 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH5) = N3.frac (-687436489276223481971) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-687436489276223481971 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1202738891211143163368437 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH5)) = N3.frac (1202738891211143163368437) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1202738891211143163368437 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1202738891211143163368437 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH5)) = q11EdgeS005G007082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P08AtanDown ^ 2) 4 1 q11EdgeS005G007082P08AtanH5 q11EdgeS005G007082P08AtanH4 q11EdgeS005G007082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b1dfbab68eeda27 : q11EdgeS005G007082P08AtanH3 = N3.frac (13089850627709583486581396716591367710775296788605) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanH3_exact : hsum (-q11EdgeS005G007082P08AtanDown ^ 2) 3 3 = q11EdgeS005G007082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge8 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (-7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P08AtanH3 = N3.frac (13089850627709583486581396716591367710775296788605) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b1dfbab68eeda27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P08AtanH4 = N3.frac (1202738891211143163368437) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de925257dbceaab2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-7561801382038458301681 : Int) * (1202738891211143163368437 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-9094872609791825321680968265025638018299442597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH4) = N3.frac (-9094872609791825321680968265025638018299442597) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-9094872609791825321680968265025638018299442597 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13089850627709583486581396716591367710775296788605 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH4)) = N3.frac (13089850627709583486581396716591367710775296788605) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13089850627709583486581396716591367710775296788605 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13089850627709583486581396716591367710775296788605 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH4)) = q11EdgeS005G007082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P08AtanDown ^ 2) 3 2 q11EdgeS005G007082P08AtanH4 q11EdgeS005G007082P08AtanH3 q11EdgeS005G007082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5ec8dfb72bf560f3 : q11EdgeS005G007082P08AtanH2 = N3.frac (110816450828201756217108366214169903147856986357039220113809148273569320863) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanH2_exact : hsum (-q11EdgeS005G007082P08AtanDown ^ 2) 2 4 = q11EdgeS005G007082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge8 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (-7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P08AtanH2 = N3.frac (110816450828201756217108366214169903147856986357039220113809148273569320863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ec8dfb72bf560f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P08AtanH3 = N3.frac (13089850627709583486581396716591367710775296788605) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b1dfbab68eeda27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-7561801382038458301681 : Int) * (13089850627709583486581396716591367710775296788605 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-98982850567291309327875266526792669854899829224954849570408481573145005 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH3) = N3.frac (-98982850567291309327875266526792669854899829224954849570408481573145005) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-98982850567291309327875266526792669854899829224954849570408481573145005 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110816450828201756217108366214169903147856986357039220113809148273569320863 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH3)) = N3.frac (110816450828201756217108366214169903147856986357039220113809148273569320863) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110816450828201756217108366214169903147856986357039220113809148273569320863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110816450828201756217108366214169903147856986357039220113809148273569320863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH3)) = q11EdgeS005G007082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P08AtanDown ^ 2) 2 3 q11EdgeS005G007082P08AtanH3 q11EdgeS005G007082P08AtanH2 q11EdgeS005G007082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6f64466f174d8a1a : q11EdgeS005G007082P08AtanH1 = N3.frac (223440666780670265754242753326677568380796370163683275688824602091128665967014260330484603587069777) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanH1_exact : hsum (-q11EdgeS005G007082P08AtanDown ^ 2) 1 5 = q11EdgeS005G007082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge8 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (-7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P08AtanH1 = N3.frac (223440666780670265754242753326677568380796370163683275688824602091128665967014260330484603587069777) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f64466f174d8a1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P08AtanH2 = N3.frac (110816450828201756217108366214169903147856986357039220113809148273569320863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ec8dfb72bf560f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-7561801382038458301681 : Int) * (110816450828201756217108366214169903147856986357039220113809148273569320863 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-837971991025292897234525821125403652487604683765265155614766730204405239952997421926415541270703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH2) = N3.frac (-837971991025292897234525821125403652487604683765265155614766730204405239952997421926415541270703) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-837971991025292897234525821125403652487604683765265155614766730204405239952997421926415541270703 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223440666780670265754242753326677568380796370163683275688824602091128665967014260330484603587069777 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH2)) = N3.frac (223440666780670265754242753326677568380796370163683275688824602091128665967014260330484603587069777) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223440666780670265754242753326677568380796370163683275688824602091128665967014260330484603587069777 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223440666780670265754242753326677568380796370163683275688824602091128665967014260330484603587069777 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH2)) = q11EdgeS005G007082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P08AtanDown ^ 2) 1 4 q11EdgeS005G007082P08AtanH2 q11EdgeS005G007082P08AtanH1 q11EdgeS005G007082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1eaea789bb114f76 : q11EdgeS005G007082P08AtanH0 = N3.frac (811719097654510538686576944244339821768993873814770878607852871753489128989428276098467973519090371657614790133180797018303) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanH0_exact : hsum (-q11EdgeS005G007082P08AtanDown ^ 2) 0 6 = q11EdgeS005G007082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge8 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (-7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P08AtanH0 = N3.frac (811719097654510538686576944244339821768993873814770878607852871753489128989428276098467973519090371657614790133180797018303) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1eaea789bb114f76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P08AtanH1 = N3.frac (223440666780670265754242753326677568380796370163683275688824602091128665967014260330484603587069777) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f64466f174d8a1a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-7561801382038458301681 : Int) * (223440666780670265754242753326677568380796370163683275688824602091128665967014260330484603587069777 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1689613942865667055037594936608918644863450926434527933804825556814871945876700209870312764153045244694709038234663395137 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH1) = N3.frac (-1689613942865667055037594936608918644863450926434527933804825556814871945876700209870312764153045244694709038234663395137) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1689613942865667055037594936608918644863450926434527933804825556814871945876700209870312764153045244694709038234663395137 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811719097654510538686576944244339821768993873814770878607852871753489128989428276098467973519090371657614790133180797018303 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH1)) = N3.frac (811719097654510538686576944244339821768993873814770878607852871753489128989428276098467973519090371657614790133180797018303) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811719097654510538686576944244339821768993873814770878607852871753489128989428276098467973519090371657614790133180797018303 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811719097654510538686576944244339821768993873814770878607852871753489128989428276098467973519090371657614790133180797018303 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P08AtanDown ^ 2)) * q11EdgeS005G007082P08AtanH1)) = q11EdgeS005G007082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P08AtanDown ^ 2) 0 5 q11EdgeS005G007082P08AtanH1 q11EdgeS005G007082P08AtanH0 q11EdgeS005G007082P08AtanH1_exact hBridge33
theorem q11EdgeS005G007082P08AtanP0_exact : (q11EdgeS005G007082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G007082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_56b141431c538553 : q11EdgeS005G007082P08AtanP1 = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanP1_exact : (q11EdgeS005G007082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G007082P08AtanP1 = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56b141431c538553
  have hBridge2 : q11EdgeS005G007082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge10 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7561801382038458301681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P08AtanP0 * (q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7561801382038458301681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7561801382038458301681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P08AtanP0 * (q11EdgeS005G007082P08AtanDown ^ 2)) = q11EdgeS005G007082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P08AtanDown ^ 2) 0 q11EdgeS005G007082P08AtanP0 q11EdgeS005G007082P08AtanP1 q11EdgeS005G007082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b1536a6a6738ff7e : q11EdgeS005G007082P08AtanP2 = N3.frac (57180840141398738001602996487252186807425761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanP2_exact : (q11EdgeS005G007082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G007082P08AtanP2 = N3.frac (57180840141398738001602996487252186807425761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b1536a6a6738ff7e
  have hBridge2 : q11EdgeS005G007082P08AtanP1 = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56b141431c538553
  have hBridge3 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge10 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7561801382038458301681 : Int) * (7561801382038458301681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (57180840141398738001602996487252186807425761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P08AtanP1 * (q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (57180840141398738001602996487252186807425761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57180840141398738001602996487252186807425761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (57180840141398738001602996487252186807425761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P08AtanP1 * (q11EdgeS005G007082P08AtanDown ^ 2)) = q11EdgeS005G007082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P08AtanDown ^ 2) 1 q11EdgeS005G007082P08AtanP1 q11EdgeS005G007082P08AtanP2 q11EdgeS005G007082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cfeb7766a0d7aef0 : q11EdgeS005G007082P08AtanP3 = N3.frac (432390156007349130434108404416023058683414615263168650167549004241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanP3_exact : (q11EdgeS005G007082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G007082P08AtanP3 = N3.frac (432390156007349130434108404416023058683414615263168650167549004241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cfeb7766a0d7aef0
  have hBridge2 : q11EdgeS005G007082P08AtanP2 = N3.frac (57180840141398738001602996487252186807425761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b1536a6a6738ff7e
  have hBridge3 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge10 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57180840141398738001602996487252186807425761 : Int) * (7561801382038458301681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (432390156007349130434108404416023058683414615263168650167549004241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P08AtanP2 * (q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (432390156007349130434108404416023058683414615263168650167549004241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (432390156007349130434108404416023058683414615263168650167549004241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (432390156007349130434108404416023058683414615263168650167549004241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P08AtanP2 * (q11EdgeS005G007082P08AtanDown ^ 2)) = q11EdgeS005G007082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P08AtanDown ^ 2) 2 q11EdgeS005G007082P08AtanP2 q11EdgeS005G007082P08AtanP3 q11EdgeS005G007082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_816b1e9dddedb801 : q11EdgeS005G007082P08AtanP4 = N3.frac (3269648479276197247736764479762226027605400705597126118481042078978442811863451526429121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanP4_exact : (q11EdgeS005G007082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G007082P08AtanP4 = N3.frac (3269648479276197247736764479762226027605400705597126118481042078978442811863451526429121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_816b1e9dddedb801
  have hBridge2 : q11EdgeS005G007082P08AtanP3 = N3.frac (432390156007349130434108404416023058683414615263168650167549004241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cfeb7766a0d7aef0
  have hBridge3 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge10 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (432390156007349130434108404416023058683414615263168650167549004241 : Int) * (7561801382038458301681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3269648479276197247736764479762226027605400705597126118481042078978442811863451526429121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P08AtanP3 * (q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (3269648479276197247736764479762226027605400705597126118481042078978442811863451526429121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3269648479276197247736764479762226027605400705597126118481042078978442811863451526429121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3269648479276197247736764479762226027605400705597126118481042078978442811863451526429121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P08AtanP3 * (q11EdgeS005G007082P08AtanDown ^ 2)) = q11EdgeS005G007082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P08AtanDown ^ 2) 3 q11EdgeS005G007082P08AtanP3 q11EdgeS005G007082P08AtanP4 q11EdgeS005G007082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_81782f4ac2c83207 : q11EdgeS005G007082P08AtanP5 = N3.frac (24724432389370691835247288885550434189780429913965882152318984275130490468709622129795987247426553080081652401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanP5_exact : (q11EdgeS005G007082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G007082P08AtanP5 = N3.frac (24724432389370691835247288885550434189780429913965882152318984275130490468709622129795987247426553080081652401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_81782f4ac2c83207
  have hBridge2 : q11EdgeS005G007082P08AtanP4 = N3.frac (3269648479276197247736764479762226027605400705597126118481042078978442811863451526429121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_816b1e9dddedb801
  have hBridge3 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge10 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3269648479276197247736764479762226027605400705597126118481042078978442811863451526429121 : Int) * (7561801382038458301681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24724432389370691835247288885550434189780429913965882152318984275130490468709622129795987247426553080081652401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P08AtanP4 * (q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (24724432389370691835247288885550434189780429913965882152318984275130490468709622129795987247426553080081652401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24724432389370691835247288885550434189780429913965882152318984275130490468709622129795987247426553080081652401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24724432389370691835247288885550434189780429913965882152318984275130490468709622129795987247426553080081652401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P08AtanP4 * (q11EdgeS005G007082P08AtanDown ^ 2)) = q11EdgeS005G007082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P08AtanDown ^ 2) 4 q11EdgeS005G007082P08AtanP4 q11EdgeS005G007082P08AtanP5 q11EdgeS005G007082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cab4d8b9772e7d95 : q11EdgeS005G007082P08AtanP6 = N3.frac (186961247012059719309790971130848136872179562079792461341036006567473188147622711885876209484299692841002554967969158122150635986081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanP6_exact : (q11EdgeS005G007082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G007082P08AtanP6 = N3.frac (186961247012059719309790971130848136872179562079792461341036006567473188147622711885876209484299692841002554967969158122150635986081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cab4d8b9772e7d95
  have hBridge2 : q11EdgeS005G007082P08AtanP5 = N3.frac (24724432389370691835247288885550434189780429913965882152318984275130490468709622129795987247426553080081652401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_81782f4ac2c83207
  have hBridge3 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86958618791 : Int) * (86958618791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7561801382038458301681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P08AtanDown ^ 2) = (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanDown) := pow_two q11EdgeS005G007082P08AtanDown
  have hBridge10 : (q11EdgeS005G007082P08AtanDown ^ 2) = N3.frac (7561801382038458301681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24724432389370691835247288885550434189780429913965882152318984275130490468709622129795987247426553080081652401 : Int) * (7561801382038458301681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (186961247012059719309790971130848136872179562079792461341036006567473188147622711885876209484299692841002554967969158122150635986081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P08AtanP5 * (q11EdgeS005G007082P08AtanDown ^ 2)) = N3.frac (186961247012059719309790971130848136872179562079792461341036006567473188147622711885876209484299692841002554967969158122150635986081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (186961247012059719309790971130848136872179562079792461341036006567473188147622711885876209484299692841002554967969158122150635986081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (186961247012059719309790971130848136872179562079792461341036006567473188147622711885876209484299692841002554967969158122150635986081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P08AtanP5 * (q11EdgeS005G007082P08AtanDown ^ 2)) = q11EdgeS005G007082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P08AtanDown ^ 2) 5 q11EdgeS005G007082P08AtanP5 q11EdgeS005G007082P08AtanP6 q11EdgeS005G007082P08AtanP5_exact hBridge19
def q11EdgeS005G007082P08AtanSeries : QI := ⟨((1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Rat) / (4095 * 2 ^ 520)), ((1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G007082P08AtanShifted : QI := ⟨((1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Rat) / (4095 * 2 ^ 520)), ((1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G007082P08AtanPositive : QI := ⟨((1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Rat) / (4095 * 2 ^ 520)), ((1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G007082P08AtanValue : QI := ⟨((-86777988203 : Rat) / 1099511627776), ((-86777988201 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9dad5fe37ea7396d : q11EdgeS005G007082P08AtanSeries.lo = N3.frac (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d939f51169fecb9 : q11EdgeS005G007082P08AtanSeries.hi = N3.frac (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanSeries_exact : atser q11EdgeS005G007082P08AtanRatio = q11EdgeS005G007082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082P08AtanRatio q11EdgeS005G007082P08AtanDown q11EdgeS005G007082P08AtanUp q11EdgeS005G007082P08AtanH0 q11EdgeS005G007082P08AtanP6 q11EdgeS005G007082P08AtanSeries
    q11EdgeS005G007082P08AtanDown_exact q11EdgeS005G007082P08AtanUp_exact q11EdgeS005G007082P08AtanH0_exact q11EdgeS005G007082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P08AtanDown = N3.frac (86958618791) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P08AtanUp = N3.frac (10869827349) (137438953472) := by simp only [q11EdgeS005G007082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P08AtanH0 = N3.frac (811719097654510538686576944244339821768993873814770878607852871753489128989428276098467973519090371657614790133180797018303) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1eaea789bb114f76
  have hBridge7 : q11EdgeS005G007082P08AtanP6 = N3.frac (186961247012059719309790971130848136872179562079792461341036006567473188147622711885876209484299692841002554967969158122150635986081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cab4d8b9772e7d95
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (86958618791 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G007082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (86958618791 : Int) * (811719097654510538686576944244339821768993873814770878607852871753489128989428276098467973519090371657614790133180797018303 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (70585971578313084155338102323233208120670821536673017777868414653826272891954320530282973288368862390053035307514737048196160026731673 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanH0) = N3.frac (70585971578313084155338102323233208120670821536673017777868414653826272891954320530282973288368862390053035307514737048196160026731673) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (86958618791 : Int) * (186961247012059719309790971130848136872179562079792461341036006567473188147622711885876209484299692841002554967969158122150635986081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16257891807611688911186574692461109314780453632197991770150754740105873388242542835777533997561275689359132951716653236589298567791824061048071 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanP6) = N3.frac (16257891807611688911186574692461109314780453632197991770150754740105873388242542835777533997561275689359132951716653236589298567791824061048071) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (16257891807611688911186574692461109314780453632197991770150754740105873388242542835777533997561275689359132951716653236589298567791824061048071 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16257891807611688911186574692461109314780453632197991770150754740105873388242542835777533997561275689359132951716653236589298567791824061048071 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanP6) / (13 : Rat)) = N3.frac (16257891807611688911186574692461109314780453632197991770150754740105873388242542835777533997561275689359132951716653236589298567791824061048071) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((70585971578313084155338102323233208120670821536673017777868414653826272891954320530282973288368862390053035307514737048196160026731673 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16257891807611688911186574692461109314780453632197991770150754740105873388242542835777533997561275689359132951716653236589298567791824061048071 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanH0) - ((q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanP6) / (13 : Rat))) = N3.frac (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((70585971578313084155338102323233208120670821536673017777868414653826272891954320530282973288368862390053035307514737048196160026731673 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16257891807611688911186574692461109314780453632197991770150754740105873388242542835777533997561275689359132951716653236589298567791824061048071 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1109331646066896970888882060941245597385433151088826554505463488769260861564618681537300113265248523202855599274360087321475442893434874101331694207229013004189 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanH0) + ((q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanP6) / (13 : Rat))) = N3.frac (1109331646066896970888882060941245597385433151088826554505463488769260861564618681537300113265248523202855599274360087321475442893434874101331694207229013004189) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((10869827349 : Int) * 1099511627776 - (86958618791 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G007082P08AtanUp - q11EdgeS005G007082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1109331646066896970888882060941245597385433151088826554505463488769260861564618681537300113265248523202855599274360087321475442893434874101331694207229013004189 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanH0) + ((q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P08AtanUp - q11EdgeS005G007082P08AtanDown)) = N3.frac (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G007082P08AtanSeries.lo = N3.frac (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dad5fe37ea7396d
  have hBridge52 : q11EdgeS005G007082P08AtanSeries.hi = N3.frac (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d939f51169fecb9
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanH0) - ((q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanP6) / (13 : Rat))) = q11EdgeS005G007082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanH0) + ((q11EdgeS005G007082P08AtanDown * q11EdgeS005G007082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P08AtanUp - q11EdgeS005G007082P08AtanDown)) = q11EdgeS005G007082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f1df10254c5420be : q11EdgeS005G007082P08AtanShifted.lo = N3.frac (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b37038850ea47ff : q11EdgeS005G007082P08AtanShifted.hi = N3.frac (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanShifted_exact : atanS q11EdgeS005G007082P08AtanReduced = q11EdgeS005G007082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082P08AtanReduced q11EdgeS005G007082P08AtanRatio q11EdgeS005G007082P08AtanIndex q11EdgeS005G007082P08AtanSeries q11EdgeS005G007082P08AtanShifted
    q11EdgeS005G007082P08AtanIndex_exact q11EdgeS005G007082P08AtanRatio_exact q11EdgeS005G007082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P08AtanSeries.lo = N3.frac (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dad5fe37ea7396d
  have hBridge5 : q11EdgeS005G007082P08AtanSeries.hi = N3.frac (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d939f51169fecb9
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G007082P08AtanSeries.lo) = N3.frac (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G007082P08AtanSeries.hi) = N3.frac (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G007082P08AtanShifted.lo = N3.frac (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1df10254c5420be
  have hBridge17 : q11EdgeS005G007082P08AtanShifted.hi = N3.frac (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b37038850ea47ff
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G007082P08AtanSeries.lo) = q11EdgeS005G007082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G007082P08AtanSeries.hi) = q11EdgeS005G007082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G007082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_af61842c5d5ea791 : q11EdgeS005G007082P08AtanPositive.lo = N3.frac (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f27565be7e50bff : q11EdgeS005G007082P08AtanPositive.hi = N3.frac (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P08AtanPositive_exact : atanP q11EdgeS005G007082P08AtanMagnitude = q11EdgeS005G007082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082P08AtanMagnitude q11EdgeS005G007082P08AtanReduced q11EdgeS005G007082P08AtanShifted q11EdgeS005G007082P08AtanPositive
    q11EdgeS005G007082P08AtanReduced_exact q11EdgeS005G007082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P08AtanMagnitude = N3.frac (353441892443255809) (4468947137000000000) := by simp only [q11EdgeS005G007082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (353441892443255809 : Int) * 1 ≤ (1 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P08AtanShifted.lo = N3.frac (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1df10254c5420be
  have hBridge10 : q11EdgeS005G007082P08AtanShifted.hi = N3.frac (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b37038850ea47ff
  have hBridge11 : q11EdgeS005G007082P08AtanPositive.lo = N3.frac (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af61842c5d5ea791
  have hBridge12 : q11EdgeS005G007082P08AtanPositive.hi = N3.frac (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f27565be7e50bff
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt15 : (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G007082P08AtanShifted.lo = q11EdgeS005G007082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G007082P08AtanShifted.hi = q11EdgeS005G007082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G007082P08AtanValue_exact : atanI q11EdgeS005G007082P08AtanArgument = q11EdgeS005G007082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082P08AtanArgument q11EdgeS005G007082P08AtanMagnitude q11EdgeS005G007082P08AtanPositive q11EdgeS005G007082P08AtanValue
    q11EdgeS005G007082P08AtanMagnitude_exact q11EdgeS005G007082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P08AtanArgument = N3.frac (-353441892443255809) (4468947137000000000) := by simp only [q11EdgeS005G007082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-353441892443255809 : Int) * 1 < (0 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P08AtanPositive.lo = N3.frac (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af61842c5d5ea791
  have hBridge10 : q11EdgeS005G007082P08AtanPositive.hi = N3.frac (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f27565be7e50bff
  have hBridge11 : (-q11EdgeS005G007082P08AtanPositive.hi) = N3.frac (-1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909) (((4095 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4095 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (-86777988203 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) ≤ (-1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1515849242437423509889875483290293896291848813366800504823295832052115245638354948099201981285095901118396267355028403329307598785587188504906188192542701387776 rfl
  have hInt14 : (-1109331646079680531202426049128753238041436167110867063899676545632029109314284578807767053479641176694900598896259578604417603014191733561738379735558271274909 : Int) * 1099511627776 < ((-86777988203 : Int)+1) * ((4095 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12539823966679999881535566402828858716067319963676617320911868100630284422368345818621738882969232300197617930219028653501699671643832639701339134733515378130943 rfl
  have hBridge15 : (rdn (-q11EdgeS005G007082P08AtanPositive.hi)) = N3.frac (-86777988203) 1099511627776 := root129_rdn_cert (-86777988203 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G007082P08AtanPositive.lo) = N3.frac (-1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459) (((4095 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4095 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt18 : ((-86777988201 : Int)-1) * ((4095 * 2 ^ 520 : Nat) : Int) < (-1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1527110959321347240443923349586813700457758240872800099310923358087836762346556320875955254262545861666327792135244608847931819047299746499244503617873438048255 rfl
  have hInt19 : (-1109331646066886728417043265577231549843376900589958242819675204034445666589132414837065520463261983356437135670675791067715861401895822843233985358070552719459 : Int) * 1099511627776 ≤ (-86777988201 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12528562249796076150981518536532338911901410536170617726424240574594562905660144445844985609991782339649686405438812447983075451382120081707000819308184641470464 rfl
  have hBridge20 : (rup (-q11EdgeS005G007082P08AtanPositive.lo)) = N3.frac (-86777988201) 1099511627776 := root129_rup_cert (-86777988201 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G007082P08AtanValue.lo = N3.frac (-86777988203) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G007082P08AtanValue.hi = N3.frac (-86777988201) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-86777988203 : Int) * 1099511627776 = (-86777988203 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G007082P08AtanPositive.hi)) = q11EdgeS005G007082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-86777988201 : Int) * 1099511627776 = (-86777988201 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G007082P08AtanPositive.lo)) = q11EdgeS005G007082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G007082P08 : EV := ⟨⟨((-13551446787 : Rat) / 1099511627776), ((-6775723391 : Rat) / 549755813888)⟩, ⟨((303951539751 : Rat) / 2199023255552), ((303951539781 : Rat) / 2199023255552)⟩, ⟨((-86777988203 : Rat) / 1099511627776), ((-86777988201 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082P08AtU_exact : edge q11EdgeS005G007082P08U q11EdgeS005G007082Y = q11EdgeS005G007082P08 := by
  refine q11Edge082_exact q11EdgeS005G007082P08U q11EdgeS005G007082Y q11EdgeS005G007082P08LogArgument q11EdgeS005G007082P08AtanArgument q11EdgeS005G007082P08LogValue q11EdgeS005G007082P08AtanValue q11EdgeS005G007082P08
    q11EdgeS005G007082P08LogArgument_exact q11EdgeS005G007082P08AtanArgument_exact q11EdgeS005G007082P08LogValue_exact q11EdgeS005G007082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P08U = N3.frac (-353441892443255809) (3904186467964045000) := by simp only [q11EdgeS005G007082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-353441892443255809 : Int) * 1 < (0 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge19 : q11EdgeS005G007082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082P08LogValue.lo = N3.frac (303951539751) (1099511627776) := by simp only [q11EdgeS005G007082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082P08LogValue.hi = N3.frac (303951539781) (1099511627776) := by simp only [q11EdgeS005G007082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (303951539751 : Int) * (2199023255552 : Int) = (303951539751 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.lo) = N3.frac (303951539751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (303951539781 : Int) * (2199023255552 : Int) = (303951539781 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.hi) = N3.frac (303951539781) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082P08AtanValue.lo = N3.frac (-86777988203) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082P08AtanValue.hi = N3.frac (-86777988201) (1099511627776) := by simp only [q11EdgeS005G007082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((303951539781 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1895071715771 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1895071715771) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-353441892443255809 : Int) * (-1895071715771 : Int) * (8585396837064358389182627840000 : Int) = (669797733537790025219092663739 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.hi) - (1 : Rat))) = N3.frac (669797733537790025219092663739) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (-86777988203 : Int) * (13414682557913059983097856 : Int) = (-1211894506045051952534375 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082P08AtanValue.lo) = N3.frac (-1211894506045051952534375) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((669797733537790025219092663739 : Int) * 13414682557913059983097856 + (-1211894506045051952534375 : Int) * 8585396837064358389182627840000) * (8585396837064358389182627840000 : Int) = (-105814750331043224402907336261 : Int) * 8585396837064358389182627840000 * 13414682557913059983097856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P08AtanValue.lo)) = N3.frac (-105814750331043224402907336261) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((303951539751 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1895071715801 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1895071715801) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (209399922855228253394698240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-353441892443255809 : Int) * (-1895071715801 : Int) * (209399922855228253394698240000 : Int) = (16336530086546177609570496049 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.lo) - (1 : Rat))) = N3.frac (16336530086546177609570496049) (209399922855228253394698240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (-86777988201 : Int) * (13414682557913059983097856 : Int) = (-1211894506017121032928125 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082P08AtanValue.hi) = N3.frac (-1211894506017121032928125) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (209399922855228253394698240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((16336530086546177609570496049 : Int) * 13414682557913059983097856 + (-1211894506017121032928125 : Int) * 209399922855228253394698240000) * (8585396837064358389182627840000 : Int) = (-105814750302564179081609661991 : Int) * 209399922855228253394698240000 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P08AtanValue.hi)) = N3.frac (-105814750302564179081609661991) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt79 : (-13551446787 : Int) * 8585396837064358389182627840000 ≤ (-105814750331043224402907336261 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-105814750331043224402907336261 : Int) * 1099511627776 < ((-13551446787 : Int)+1) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P08AtanValue.lo))) = N3.frac (-13551446787) 1099511627776 := root129_rdn_cert (-13551446787 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt83 : ((-13551446782 : Int)-1) * 8585396837064358389182627840000 < (-105814750302564179081609661991 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-105814750302564179081609661991 : Int) * 1099511627776 ≤ (-13551446782 : Int) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P08AtanValue.hi))) = N3.frac (-13551446782) 1099511627776 := root129_rup_cert (-13551446782 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082P08.g.lo = N3.frac (-13551446787) (1099511627776) := by simp only [q11EdgeS005G007082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-13551446787 : Int) * 1099511627776 = (-13551446787 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P08AtanValue.lo))) = q11EdgeS005G007082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082P08.g.hi = N3.frac (-6775723391) (549755813888) := by simp only [q11EdgeS005G007082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-13551446782 : Int) * 549755813888 = (-6775723391 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P08AtanValue.hi))) = q11EdgeS005G007082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082P08.l.lo = N3.frac (303951539751) (2199023255552) := by simp only [q11EdgeS005G007082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (303951539751 : Int) * 2199023255552 = (303951539751 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.lo) = q11EdgeS005G007082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082P08.l.hi = N3.frac (303951539781) (2199023255552) := by simp only [q11EdgeS005G007082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (303951539781 : Int) * 2199023255552 = (303951539781 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P08LogValue.hi) = q11EdgeS005G007082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082P08.a.lo = N3.frac (-86777988203) (1099511627776) := by simp only [q11EdgeS005G007082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-86777988203 : Int) * 1099511627776 = (-86777988203 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082P08AtanValue.lo = q11EdgeS005G007082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082P08.a.hi = N3.frac (-86777988201) (1099511627776) := by simp only [q11EdgeS005G007082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-86777988201 : Int) * 1099511627776 = (-86777988201 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082P08AtanValue.hi = q11EdgeS005G007082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082P08_exact : edge (q11EdgeS005G007082X - pinnedEdge 8) q11EdgeS005G007082Y = q11EdgeS005G007082P08 := by
  rw [q11EdgeS005G007082P08U_exact]
  exact q11EdgeS005G007082P08AtU_exact

end Li2Lean.P0.Q11Data
end
