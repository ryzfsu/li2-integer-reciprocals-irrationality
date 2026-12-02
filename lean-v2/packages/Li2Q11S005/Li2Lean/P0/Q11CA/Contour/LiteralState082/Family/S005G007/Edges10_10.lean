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

def q11EdgeS005G007082F01U : Rat := ((10383070894457867941 : Rat) / 3904186467964045000)
def q11EdgeS005G007082F01LogArgument : Rat := ((127779649712638606588195261559395579481 : Rat) / 15242671976633564975087412762025000000)
def q11EdgeS005G007082F01AtanArgument : Rat := ((10383070894457867941 : Rat) / 4468947137000000000)
theorem q11EdgeS005G007082F01U_exact : q11EdgeS005G007082X + frequencyEdge 1 = q11EdgeS005G007082F01U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 2 + (3 : Int) * 3904186467964045000) * (3904186467964045000 : Int) = (10383070894457867941 : Int) * 3904186467964045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X + frequencyEdge 1) = N3.frac (10383070894457867941) (3904186467964045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082F01U = N3.frac (10383070894457867941) (3904186467964045000) := by simp only [q11EdgeS005G007082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10383070894457867941 : Int) * 3904186467964045000 = (10383070894457867941 : Int) * 3904186467964045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X + frequencyEdge 1) = q11EdgeS005G007082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082F01LogArgument_exact : q11EdgeS005G007082F01U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082F01LogArgument := by
  have hBridge1 : q11EdgeS005G007082F01U = N3.frac (10383070894457867941) (3904186467964045000) := by simp only [q11EdgeS005G007082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10383070894457867941 : Int) * (10383070894457867941 : Int) * (15242671976633564975087412762025000000 : Int) = (107808161199338109819195261559395579481 : Int) * 3904186467964045000 * 3904186467964045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F01U * q11EdgeS005G007082F01U) = N3.frac (107808161199338109819195261559395579481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01U ^ 2) = (q11EdgeS005G007082F01U * q11EdgeS005G007082F01U) := pow_two q11EdgeS005G007082F01U
  have hBridge8 : (q11EdgeS005G007082F01U ^ 2) = N3.frac (107808161199338109819195261559395579481) (15242671976633564975087412762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((107808161199338109819195261559395579481 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 15242671976633564975087412762025000000) * (15242671976633564975087412762025000000 : Int) = (127779649712638606588195261559395579481 : Int) * 15242671976633564975087412762025000000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082F01U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (127779649712638606588195261559395579481) (15242671976633564975087412762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082F01LogArgument = N3.frac (127779649712638606588195261559395579481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (127779649712638606588195261559395579481 : Int) * 15242671976633564975087412762025000000 = (127779649712638606588195261559395579481 : Int) * 15242671976633564975087412762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082F01U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082F01AtanArgument_exact : q11EdgeS005G007082F01U / q11EdgeS005G007082Y = q11EdgeS005G007082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G007082F01U = N3.frac (10383070894457867941) (3904186467964045000) := by simp only [q11EdgeS005G007082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (10383070894457867941 : Int) * 780837293592809 * (4468947137000000000 : Int) = (10383070894457867941 : Int) * 3904186467964045000 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F01U / q11EdgeS005G007082Y) = N3.frac (10383070894457867941) (4468947137000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082F01AtanArgument = N3.frac (10383070894457867941) (4468947137000000000) := by simp only [q11EdgeS005G007082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10383070894457867941 : Int) * 4468947137000000000 = (10383070894457867941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082F01U / q11EdgeS005G007082Y) = q11EdgeS005G007082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082F01LogK : Int := 3
def q11EdgeS005G007082F01LogDown : Rat := ((1152153727275 : Rat) / 1099511627776)
def q11EdgeS005G007082F01LogUp : Rat := ((288038431819 : Rat) / 274877906944)
def q11EdgeS005G007082F01LogY : Rat := ((52642099499 : Rat) / 2251665355051)
theorem q11EdgeS005G007082F01LogK_exact : logRed q11EdgeS005G007082F01LogArgument = q11EdgeS005G007082F01LogK := by
  have hBridge1 : q11EdgeS005G007082F01LogArgument = N3.frac (127779649712638606588195261559395579481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15242671976633564975087412762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (577650064449966743366490902774458921 : Int) * 127779649712638606588195261559395579481 + (-4842453016442965467219611523568929481 : Int) * 15242671976633564975087412762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082F01LogArgument.num = (127779649712638606588195261559395579481 : Int) ∧ q11EdgeS005G007082F01LogArgument.den = (15242671976633564975087412762025000000 : Nat) := N3.canonical hInt2 (577650064449966743366490902774458921) (-4842453016442965467219611523568929481) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 127779649712638606588195261559395579481 := by decide +kernel
  have hInt6 : (127779649712638606588195261559395579481 : Nat) < 2 ^ (126 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 127779649712638606588195261559395579481 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 15242671976633564975087412762025000000 := by decide +kernel
  have hInt9 : (15242671976633564975087412762025000000 : Nat) < 2 ^ (123 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 15242671976633564975087412762025000000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (121941375813068519800699302096200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (127779649712638606588195261559395579481 : Int) * 1 * (121941375813068519800699302096200000000 : Int) = (127779649712638606588195261559395579481 : Int) * 15242671976633564975087412762025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082F01LogArgument / pow2z (3 : Int)) = N3.frac (127779649712638606588195261559395579481) (121941375813068519800699302096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (121941375813068519800699302096200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (127779649712638606588195261559395579481 : Int) * 3 ≤ (4 : Int) * 121941375813068519800699302096200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (121941375813068519800699302096200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 121941375813068519800699302096200000000 ≤ (127779649712638606588195261559395579481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 123 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 127779649712638606588195261559395579481 : Int) - (Nat.log2 15242671976633564975087412762025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082F01LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G007082F01LogDown_exact : rdn (q11EdgeS005G007082F01LogArgument / pow2z q11EdgeS005G007082F01LogK) = q11EdgeS005G007082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G007082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G007082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F01LogArgument = N3.frac (127779649712638606588195261559395579481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (121941375813068519800699302096200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (127779649712638606588195261559395579481 : Int) * 1 * (121941375813068519800699302096200000000 : Int) = (127779649712638606588195261559395579481 : Int) * 15242671976633564975087412762025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F01LogArgument / pow2z q11EdgeS005G007082F01LogK) = N3.frac (127779649712638606588195261559395579481) (121941375813068519800699302096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (121941375813068519800699302096200000000 : Nat) := by decide +kernel
  have hInt17 : (1152153727275 : Int) * 121941375813068519800699302096200000000 ≤ (127779649712638606588195261559395579481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (127779649712638606588195261559395579481 : Int) * 1099511627776 < ((1152153727275 : Int)+1) * 121941375813068519800699302096200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082F01LogArgument / pow2z q11EdgeS005G007082F01LogK)) = N3.frac (1152153727275) 1099511627776 := root129_rdn_cert (1152153727275 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082F01LogDown = N3.frac (1152153727275) (1099511627776) := by simp only [q11EdgeS005G007082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1152153727275 : Int) * 1099511627776 = (1152153727275 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082F01LogArgument / pow2z q11EdgeS005G007082F01LogK)) = q11EdgeS005G007082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082F01LogUp_exact : rup (q11EdgeS005G007082F01LogArgument / pow2z q11EdgeS005G007082F01LogK) = q11EdgeS005G007082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G007082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G007082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F01LogArgument = N3.frac (127779649712638606588195261559395579481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15242671976633564975087412762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (121941375813068519800699302096200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (127779649712638606588195261559395579481 : Int) * 1 * (121941375813068519800699302096200000000 : Int) = (127779649712638606588195261559395579481 : Int) * 15242671976633564975087412762025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F01LogArgument / pow2z q11EdgeS005G007082F01LogK) = N3.frac (127779649712638606588195261559395579481) (121941375813068519800699302096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (121941375813068519800699302096200000000 : Nat) := by decide +kernel
  have hInt17 : ((1152153727276 : Int)-1) * 121941375813068519800699302096200000000 < (127779649712638606588195261559395579481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (127779649712638606588195261559395579481 : Int) * 1099511627776 ≤ (1152153727276 : Int) * 121941375813068519800699302096200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082F01LogArgument / pow2z q11EdgeS005G007082F01LogK)) = N3.frac (1152153727276) 1099511627776 := root129_rup_cert (1152153727276 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082F01LogUp = N3.frac (288038431819) (274877906944) := by simp only [q11EdgeS005G007082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1152153727276 : Int) * 274877906944 = (288038431819 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082F01LogArgument / pow2z q11EdgeS005G007082F01LogK)) = q11EdgeS005G007082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082F01LogY_exact : logCoordinate q11EdgeS005G007082F01LogDown = q11EdgeS005G007082F01LogY := by
  have hBridge1 : q11EdgeS005G007082F01LogDown = N3.frac (1152153727275) (1099511627776) := by simp only [q11EdgeS005G007082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1152153727275 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (52642099499 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082F01LogDown - (1 : Rat)) = N3.frac (52642099499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1152153727275 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2251665355051 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082F01LogDown + (1 : Rat)) = N3.frac (2251665355051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52642099499 : Int) * 1099511627776 * (2251665355051 : Int) = (52642099499 : Int) * 1099511627776 * (2251665355051 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082F01LogDown - (1 : Rat)) / (q11EdgeS005G007082F01LogDown + (1 : Rat))) = N3.frac (52642099499) (2251665355051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082F01LogDown = ((q11EdgeS005G007082F01LogDown - (1 : Rat)) / (q11EdgeS005G007082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082F01LogDown = N3.frac (52642099499) (2251665355051) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52642099499 : Int) * 2251665355051 = (52642099499 : Int) * 2251665355051 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082F01LogDown = q11EdgeS005G007082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082F01LogH0 : Rat := ((150775270247969579165332606874430527882300986574731279883680023529607970082666983993555480515144681638313570610949955047439804 : Rat) / 150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045)
def q11EdgeS005G007082F01LogH1 : Rat := ((9914355427694860115128331027203965280147902918614687332375153743745656637319443732471018675654895759 : Rat) / 29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045)
def q11EdgeS005G007082F01LogH2 : Rat := ((1173370537240932498795703381143037755870724374343820063295407829926846795744 : Rat) / 5864562077346591475557346219223663600566028922593423128287548727116066301045)
def q11EdgeS005G007082F01LogH3 : Rat := ((33063172562532803795992239377359715242979059250107 : Rat) / 231343814460045790088164269977966599930111630666809)
def q11EdgeS005G007082F01LogH4 : Rat := ((5072264208933033486163420 : Rat) / 45629971840232513020913409)
def q11EdgeS005G007082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082F01LogP1 : Rat := ((2771190639662616051001 : Rat) / 5069996871136945891212601)
def q11EdgeS005G007082F01LogP2 : Rat := ((7679497561353699117009295590322159833102001 : Rat) / 25704868273338421120907141108662955547790181185201)
def q11EdgeS005G007082F01LogP3 : Rat := ((21281351759335257508854723436600988397222060165359828142651153001 : Rat) / 130323601718813143901274360427192524457022864946520513961945527269245917801)
def q11EdgeS005G007082F01LogP4 : Rat := ((58974682794837411733926581265787318658295937252440649680815990217015489139262070204001 : Rat) / 660740252949680143196552665781484948842408750445802433463937073572313755894768460825339657061410401)
def q11EdgeS005G007082F01LogP5 : Rat := ((163430088938125364346597884350012919844780242082199367948769919311538044565663468726596629048438169090255001 : Rat) / 3349951015089112509257587317391251901432208397783360759271188658566742656681893447665071184736972192170692596512525203663001)
def q11EdgeS005G007082F01LogP6 : Rat := ((452895932704561860032679250963177413780219200501222586882523574787911647402480173105087304635132452231928388843439108514711306001 : Rat) / 16984241164963836235382862124921417475305214103893337885997624441114042336297758358104270219919494244158694218666672041624245481856616506502848675601)
theorem q11EdgeS005G007082F01LogH6_exact : hsum (q11EdgeS005G007082F01LogY ^ 2) 6 0 = q11EdgeS005G007082F01LogH6 := by
  have hBridge1 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge8 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082F01LogH5_exact : hsum (q11EdgeS005G007082F01LogY ^ 2) 5 1 = q11EdgeS005G007082F01LogH5 := by
  have hBridge1 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge8 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2771190639662616051001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5069996871136945891212601 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH6)) = q11EdgeS005G007082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F01LogY ^ 2) 5 0 q11EdgeS005G007082F01LogH6 q11EdgeS005G007082F01LogH5 q11EdgeS005G007082F01LogH6_exact hBridge32
theorem q11EdgeS005G007082F01LogH4_exact : hsum (q11EdgeS005G007082F01LogY ^ 2) 4 2 = q11EdgeS005G007082F01LogH4 := by
  have hBridge1 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge8 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F01LogH4 = N3.frac (5072264208933033486163420) (45629971840232513020913409) := by simp only [q11EdgeS005G007082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2771190639662616051001 : Int) * (1 : Int) * (5069996871136945891212601 : Int) = (251926421787510550091 : Int) * 5069996871136945891212601 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH5) = N3.frac (251926421787510550091) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (45629971840232513020913409 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5069996871136945891212601 + (251926421787510550091 : Int) * 9) * (45629971840232513020913409 : Int) = (5072264208933033486163420 : Int) * 9 * 5069996871136945891212601 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH5)) = N3.frac (5072264208933033486163420) (45629971840232513020913409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45629971840232513020913409 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (45629971840232513020913409 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5072264208933033486163420 : Int) * 45629971840232513020913409 = (5072264208933033486163420 : Int) * 45629971840232513020913409 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH5)) = q11EdgeS005G007082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F01LogY ^ 2) 4 1 q11EdgeS005G007082F01LogH5 q11EdgeS005G007082F01LogH4 q11EdgeS005G007082F01LogH5_exact hBridge32
theorem q11EdgeS005G007082F01LogH3_exact : hsum (q11EdgeS005G007082F01LogY ^ 2) 3 3 = q11EdgeS005G007082F01LogH3 := by
  have hBridge1 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge8 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F01LogH3 = N3.frac (33063172562532803795992239377359715242979059250107) (231343814460045790088164269977966599930111630666809) := by simp only [q11EdgeS005G007082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F01LogH4 = N3.frac (5072264208933033486163420) (45629971840232513020913409) := by simp only [q11EdgeS005G007082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (45629971840232513020913409 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (231343814460045790088164269977966599930111630666809 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2771190639662616051001 : Int) * (5072264208933033486163420 : Int) * (231343814460045790088164269977966599930111630666809 : Int) = (14056211097690926254486523364486681534540583420 : Int) * 5069996871136945891212601 * 45629971840232513020913409 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH4) = N3.frac (14056211097690926254486523364486681534540583420) (231343814460045790088164269977966599930111630666809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (231343814460045790088164269977966599930111630666809 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (231343814460045790088164269977966599930111630666809 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 231343814460045790088164269977966599930111630666809 + (14056211097690926254486523364486681534540583420 : Int) * 7) * (231343814460045790088164269977966599930111630666809 : Int) = (33063172562532803795992239377359715242979059250107 : Int) * 7 * 231343814460045790088164269977966599930111630666809 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH4)) = N3.frac (33063172562532803795992239377359715242979059250107) (231343814460045790088164269977966599930111630666809) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231343814460045790088164269977966599930111630666809 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (231343814460045790088164269977966599930111630666809 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (33063172562532803795992239377359715242979059250107 : Int) * 231343814460045790088164269977966599930111630666809 = (33063172562532803795992239377359715242979059250107 : Int) * 231343814460045790088164269977966599930111630666809 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH4)) = q11EdgeS005G007082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F01LogY ^ 2) 3 2 q11EdgeS005G007082F01LogH4 q11EdgeS005G007082F01LogH3 q11EdgeS005G007082F01LogH4_exact hBridge32
theorem q11EdgeS005G007082F01LogH2_exact : hsum (q11EdgeS005G007082F01LogY ^ 2) 2 4 = q11EdgeS005G007082F01LogH2 := by
  have hBridge1 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge8 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F01LogH2 = N3.frac (1173370537240932498795703381143037755870724374343820063295407829926846795744) (5864562077346591475557346219223663600566028922593423128287548727116066301045) := by simp only [q11EdgeS005G007082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F01LogH3 = N3.frac (33063172562532803795992239377359715242979059250107) (231343814460045790088164269977966599930111630666809) := by simp only [q11EdgeS005G007082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (231343814460045790088164269977966599930111630666809 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1172912415469318295111469243844732720113205784518684625657509745423213260209 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2771190639662616051001 : Int) * (33063172562532803795992239377359715242979059250107 : Int) * (1172912415469318295111469243844732720113205784518684625657509745423213260209 : Int) = (91624354322840736846827459661007151503717965027087527579616900726707107 : Int) * 5069996871136945891212601 * 231343814460045790088164269977966599930111630666809 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH3) = N3.frac (91624354322840736846827459661007151503717965027087527579616900726707107) (1172912415469318295111469243844732720113205784518684625657509745423213260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1172912415469318295111469243844732720113205784518684625657509745423213260209 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5864562077346591475557346219223663600566028922593423128287548727116066301045 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1172912415469318295111469243844732720113205784518684625657509745423213260209 + (91624354322840736846827459661007151503717965027087527579616900726707107 : Int) * 5) * (5864562077346591475557346219223663600566028922593423128287548727116066301045 : Int) = (1173370537240932498795703381143037755870724374343820063295407829926846795744 : Int) * 5 * 1172912415469318295111469243844732720113205784518684625657509745423213260209 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH3)) = N3.frac (1173370537240932498795703381143037755870724374343820063295407829926846795744) (5864562077346591475557346219223663600566028922593423128287548727116066301045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5864562077346591475557346219223663600566028922593423128287548727116066301045 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5864562077346591475557346219223663600566028922593423128287548727116066301045 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1173370537240932498795703381143037755870724374343820063295407829926846795744 : Int) * 5864562077346591475557346219223663600566028922593423128287548727116066301045 = (1173370537240932498795703381143037755870724374343820063295407829926846795744 : Int) * 5864562077346591475557346219223663600566028922593423128287548727116066301045 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH3)) = q11EdgeS005G007082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F01LogY ^ 2) 2 3 q11EdgeS005G007082F01LogH3 q11EdgeS005G007082F01LogH2 q11EdgeS005G007082F01LogH3_exact hBridge32
theorem q11EdgeS005G007082F01LogH1_exact : hsum (q11EdgeS005G007082F01LogY ^ 2) 1 5 = q11EdgeS005G007082F01LogH1 := by
  have hBridge1 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge8 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F01LogH1 = N3.frac (9914355427694860115128331027203965280147902918614687332375153743745656637319443732471018675654895759) (29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045) := by simp only [q11EdgeS005G007082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F01LogH2 = N3.frac (1173370537240932498795703381143037755870724374343820063295407829926846795744) (5864562077346591475557346219223663600566028922593423128287548727116066301045) := by simp only [q11EdgeS005G007082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5864562077346591475557346219223663600566028922593423128287548727116066301045 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2771190639662616051001 : Int) * (1173370537240932498795703381143037755870724374343820063295407829926846795744 : Int) * (29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 : Int) = (3251633449657967180041040481691047511771661927650830416097640160950298897916820090923819733739744 : Int) * 5069996871136945891212601 * 5864562077346591475557346219223663600566028922593423128287548727116066301045 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH2) = N3.frac (3251633449657967180041040481691047511771661927650830416097640160950298897916820090923819733739744) (29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 + (3251633449657967180041040481691047511771661927650830416097640160950298897916820090923819733739744 : Int) * 3) * (29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 : Int) = (9914355427694860115128331027203965280147902918614687332375153743745656637319443732471018675654895759 : Int) * 3 * 29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH2)) = N3.frac (9914355427694860115128331027203965280147902918614687332375153743745656637319443732471018675654895759) (29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9914355427694860115128331027203965280147902918614687332375153743745656637319443732471018675654895759 : Int) * 29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 = (9914355427694860115128331027203965280147902918614687332375153743745656637319443732471018675654895759 : Int) * 29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH2)) = q11EdgeS005G007082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F01LogY ^ 2) 1 4 q11EdgeS005G007082F01LogH2 q11EdgeS005G007082F01LogH1 q11EdgeS005G007082F01LogH2_exact hBridge32
theorem q11EdgeS005G007082F01LogH0_exact : hsum (q11EdgeS005G007082F01LogY ^ 2) 0 6 = q11EdgeS005G007082F01LogH0 := by
  have hBridge1 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge8 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082F01LogH0 = N3.frac (150775270247969579165332606874430527882300986574731279883680023529607970082666983993555480515144681638313570610949955047439804) (150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045) := by simp only [q11EdgeS005G007082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082F01LogH1 = N3.frac (9914355427694860115128331027203965280147902918614687332375153743745656637319443732471018675654895759) (29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045) := by simp only [q11EdgeS005G007082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2771190639662616051001 : Int) * (9914355427694860115128331027203965280147902918614687332375153743745656637319443732471018675654895759 : Int) * (150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 : Int) = (27474568959516248741177591824192317851608674480045716476533894104550531981778848627277201980932990632403767886320882604759 : Int) * 5069996871136945891212601 * 29733311382735606443844869960166822697908393770061109505877168310754119015264580737140284567763468045 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH1) = N3.frac (27474568959516248741177591824192317851608674480045716476533894104550531981778848627277201980932990632403767886320882604759) (150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 + (27474568959516248741177591824192317851608674480045716476533894104550531981778848627277201980932990632403767886320882604759 : Int) * 1) * (150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 : Int) = (150775270247969579165332606874430527882300986574731279883680023529607970082666983993555480515144681638313570610949955047439804 : Int) * 1 * 150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH1)) = N3.frac (150775270247969579165332606874430527882300986574731279883680023529607970082666983993555480515144681638313570610949955047439804) (150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (150775270247969579165332606874430527882300986574731279883680023529607970082666983993555480515144681638313570610949955047439804 : Int) * 150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 = (150775270247969579165332606874430527882300986574731279883680023529607970082666983993555480515144681638313570610949955047439804 : Int) * 150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082F01LogY ^ 2) * q11EdgeS005G007082F01LogH1)) = q11EdgeS005G007082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082F01LogY ^ 2) 0 5 q11EdgeS005G007082F01LogH1 q11EdgeS005G007082F01LogH0 q11EdgeS005G007082F01LogH1_exact hBridge32
theorem q11EdgeS005G007082F01LogP0_exact : (q11EdgeS005G007082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082F01LogP0 := by
  have hBridge1 : q11EdgeS005G007082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082F01LogP1_exact : (q11EdgeS005G007082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082F01LogP1 := by
  have hBridge1 : q11EdgeS005G007082F01LogP1 = N3.frac (2771190639662616051001) (5069996871136945891212601) := by simp only [q11EdgeS005G007082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge10 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2771190639662616051001 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 1 * 5069996871136945891212601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F01LogP0 * (q11EdgeS005G007082F01LogY ^ 2)) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2771190639662616051001 : Int) * 5069996871136945891212601 = (2771190639662616051001 : Int) * 5069996871136945891212601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F01LogP0 * (q11EdgeS005G007082F01LogY ^ 2)) = q11EdgeS005G007082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F01LogY ^ 2) 0 q11EdgeS005G007082F01LogP0 q11EdgeS005G007082F01LogP1 q11EdgeS005G007082F01LogP0_exact hBridge19
theorem q11EdgeS005G007082F01LogP2_exact : (q11EdgeS005G007082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082F01LogP2 := by
  have hBridge1 : q11EdgeS005G007082F01LogP2 = N3.frac (7679497561353699117009295590322159833102001) (25704868273338421120907141108662955547790181185201) := by simp only [q11EdgeS005G007082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F01LogP1 = N3.frac (2771190639662616051001) (5069996871136945891212601) := by simp only [q11EdgeS005G007082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge10 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge9.trans hBridge8
  have hInt11 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25704868273338421120907141108662955547790181185201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2771190639662616051001 : Int) * (2771190639662616051001 : Int) * (25704868273338421120907141108662955547790181185201 : Int) = (7679497561353699117009295590322159833102001 : Int) * 5069996871136945891212601 * 5069996871136945891212601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F01LogP1 * (q11EdgeS005G007082F01LogY ^ 2)) = N3.frac (7679497561353699117009295590322159833102001) (25704868273338421120907141108662955547790181185201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25704868273338421120907141108662955547790181185201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25704868273338421120907141108662955547790181185201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7679497561353699117009295590322159833102001 : Int) * 25704868273338421120907141108662955547790181185201 = (7679497561353699117009295590322159833102001 : Int) * 25704868273338421120907141108662955547790181185201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F01LogP1 * (q11EdgeS005G007082F01LogY ^ 2)) = q11EdgeS005G007082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F01LogY ^ 2) 1 q11EdgeS005G007082F01LogP1 q11EdgeS005G007082F01LogP2 q11EdgeS005G007082F01LogP1_exact hBridge19
theorem q11EdgeS005G007082F01LogP3_exact : (q11EdgeS005G007082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082F01LogP3 := by
  have hBridge1 : q11EdgeS005G007082F01LogP3 = N3.frac (21281351759335257508854723436600988397222060165359828142651153001) (130323601718813143901274360427192524457022864946520513961945527269245917801) := by simp only [q11EdgeS005G007082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F01LogP2 = N3.frac (7679497561353699117009295590322159833102001) (25704868273338421120907141108662955547790181185201) := by simp only [q11EdgeS005G007082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge10 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge9.trans hBridge8
  have hInt11 : (25704868273338421120907141108662955547790181185201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (130323601718813143901274360427192524457022864946520513961945527269245917801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7679497561353699117009295590322159833102001 : Int) * (2771190639662616051001 : Int) * (130323601718813143901274360427192524457022864946520513961945527269245917801 : Int) = (21281351759335257508854723436600988397222060165359828142651153001 : Int) * 25704868273338421120907141108662955547790181185201 * 5069996871136945891212601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F01LogP2 * (q11EdgeS005G007082F01LogY ^ 2)) = N3.frac (21281351759335257508854723436600988397222060165359828142651153001) (130323601718813143901274360427192524457022864946520513961945527269245917801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130323601718813143901274360427192524457022864946520513961945527269245917801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (130323601718813143901274360427192524457022864946520513961945527269245917801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21281351759335257508854723436600988397222060165359828142651153001 : Int) * 130323601718813143901274360427192524457022864946520513961945527269245917801 = (21281351759335257508854723436600988397222060165359828142651153001 : Int) * 130323601718813143901274360427192524457022864946520513961945527269245917801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F01LogP2 * (q11EdgeS005G007082F01LogY ^ 2)) = q11EdgeS005G007082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F01LogY ^ 2) 2 q11EdgeS005G007082F01LogP2 q11EdgeS005G007082F01LogP3 q11EdgeS005G007082F01LogP2_exact hBridge19
theorem q11EdgeS005G007082F01LogP4_exact : (q11EdgeS005G007082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082F01LogP4 := by
  have hBridge1 : q11EdgeS005G007082F01LogP4 = N3.frac (58974682794837411733926581265787318658295937252440649680815990217015489139262070204001) (660740252949680143196552665781484948842408750445802433463937073572313755894768460825339657061410401) := by simp only [q11EdgeS005G007082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F01LogP3 = N3.frac (21281351759335257508854723436600988397222060165359828142651153001) (130323601718813143901274360427192524457022864946520513961945527269245917801) := by simp only [q11EdgeS005G007082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge10 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge9.trans hBridge8
  have hInt11 : (130323601718813143901274360427192524457022864946520513961945527269245917801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (660740252949680143196552665781484948842408750445802433463937073572313755894768460825339657061410401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21281351759335257508854723436600988397222060165359828142651153001 : Int) * (2771190639662616051001 : Int) * (660740252949680143196552665781484948842408750445802433463937073572313755894768460825339657061410401 : Int) = (58974682794837411733926581265787318658295937252440649680815990217015489139262070204001 : Int) * 130323601718813143901274360427192524457022864946520513961945527269245917801 * 5069996871136945891212601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F01LogP3 * (q11EdgeS005G007082F01LogY ^ 2)) = N3.frac (58974682794837411733926581265787318658295937252440649680815990217015489139262070204001) (660740252949680143196552665781484948842408750445802433463937073572313755894768460825339657061410401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (660740252949680143196552665781484948842408750445802433463937073572313755894768460825339657061410401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (660740252949680143196552665781484948842408750445802433463937073572313755894768460825339657061410401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (58974682794837411733926581265787318658295937252440649680815990217015489139262070204001 : Int) * 660740252949680143196552665781484948842408750445802433463937073572313755894768460825339657061410401 = (58974682794837411733926581265787318658295937252440649680815990217015489139262070204001 : Int) * 660740252949680143196552665781484948842408750445802433463937073572313755894768460825339657061410401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F01LogP3 * (q11EdgeS005G007082F01LogY ^ 2)) = q11EdgeS005G007082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F01LogY ^ 2) 3 q11EdgeS005G007082F01LogP3 q11EdgeS005G007082F01LogP4 q11EdgeS005G007082F01LogP3_exact hBridge19
theorem q11EdgeS005G007082F01LogP5_exact : (q11EdgeS005G007082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082F01LogP5 := by
  have hBridge1 : q11EdgeS005G007082F01LogP5 = N3.frac (163430088938125364346597884350012919844780242082199367948769919311538044565663468726596629048438169090255001) (3349951015089112509257587317391251901432208397783360759271188658566742656681893447665071184736972192170692596512525203663001) := by simp only [q11EdgeS005G007082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F01LogP4 = N3.frac (58974682794837411733926581265787318658295937252440649680815990217015489139262070204001) (660740252949680143196552665781484948842408750445802433463937073572313755894768460825339657061410401) := by simp only [q11EdgeS005G007082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge10 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge9.trans hBridge8
  have hInt11 : (660740252949680143196552665781484948842408750445802433463937073572313755894768460825339657061410401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3349951015089112509257587317391251901432208397783360759271188658566742656681893447665071184736972192170692596512525203663001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58974682794837411733926581265787318658295937252440649680815990217015489139262070204001 : Int) * (2771190639662616051001 : Int) * (3349951015089112509257587317391251901432208397783360759271188658566742656681893447665071184736972192170692596512525203663001 : Int) = (163430088938125364346597884350012919844780242082199367948769919311538044565663468726596629048438169090255001 : Int) * 660740252949680143196552665781484948842408750445802433463937073572313755894768460825339657061410401 * 5069996871136945891212601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F01LogP4 * (q11EdgeS005G007082F01LogY ^ 2)) = N3.frac (163430088938125364346597884350012919844780242082199367948769919311538044565663468726596629048438169090255001) (3349951015089112509257587317391251901432208397783360759271188658566742656681893447665071184736972192170692596512525203663001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3349951015089112509257587317391251901432208397783360759271188658566742656681893447665071184736972192170692596512525203663001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3349951015089112509257587317391251901432208397783360759271188658566742656681893447665071184736972192170692596512525203663001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (163430088938125364346597884350012919844780242082199367948769919311538044565663468726596629048438169090255001 : Int) * 3349951015089112509257587317391251901432208397783360759271188658566742656681893447665071184736972192170692596512525203663001 = (163430088938125364346597884350012919844780242082199367948769919311538044565663468726596629048438169090255001 : Int) * 3349951015089112509257587317391251901432208397783360759271188658566742656681893447665071184736972192170692596512525203663001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F01LogP4 * (q11EdgeS005G007082F01LogY ^ 2)) = q11EdgeS005G007082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F01LogY ^ 2) 4 q11EdgeS005G007082F01LogP4 q11EdgeS005G007082F01LogP5 q11EdgeS005G007082F01LogP4_exact hBridge19
theorem q11EdgeS005G007082F01LogP6_exact : (q11EdgeS005G007082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082F01LogP6 := by
  have hBridge1 : q11EdgeS005G007082F01LogP6 = N3.frac (452895932704561860032679250963177413780219200501222586882523574787911647402480173105087304635132452231928388843439108514711306001) (16984241164963836235382862124921417475305214103893337885997624441114042336297758358104270219919494244158694218666672041624245481856616506502848675601) := by simp only [q11EdgeS005G007082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082F01LogP5 = N3.frac (163430088938125364346597884350012919844780242082199367948769919311538044565663468726596629048438169090255001) (3349951015089112509257587317391251901432208397783360759271188658566742656681893447665071184736972192170692596512525203663001) := by simp only [q11EdgeS005G007082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge10 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge9.trans hBridge8
  have hInt11 : (3349951015089112509257587317391251901432208397783360759271188658566742656681893447665071184736972192170692596512525203663001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16984241164963836235382862124921417475305214103893337885997624441114042336297758358104270219919494244158694218666672041624245481856616506502848675601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (163430088938125364346597884350012919844780242082199367948769919311538044565663468726596629048438169090255001 : Int) * (2771190639662616051001 : Int) * (16984241164963836235382862124921417475305214103893337885997624441114042336297758358104270219919494244158694218666672041624245481856616506502848675601 : Int) = (452895932704561860032679250963177413780219200501222586882523574787911647402480173105087304635132452231928388843439108514711306001 : Int) * 3349951015089112509257587317391251901432208397783360759271188658566742656681893447665071184736972192170692596512525203663001 * 5069996871136945891212601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082F01LogP5 * (q11EdgeS005G007082F01LogY ^ 2)) = N3.frac (452895932704561860032679250963177413780219200501222586882523574787911647402480173105087304635132452231928388843439108514711306001) (16984241164963836235382862124921417475305214103893337885997624441114042336297758358104270219919494244158694218666672041624245481856616506502848675601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16984241164963836235382862124921417475305214103893337885997624441114042336297758358104270219919494244158694218666672041624245481856616506502848675601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16984241164963836235382862124921417475305214103893337885997624441114042336297758358104270219919494244158694218666672041624245481856616506502848675601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (452895932704561860032679250963177413780219200501222586882523574787911647402480173105087304635132452231928388843439108514711306001 : Int) * 16984241164963836235382862124921417475305214103893337885997624441114042336297758358104270219919494244158694218666672041624245481856616506502848675601 = (452895932704561860032679250963177413780219200501222586882523574787911647402480173105087304635132452231928388843439108514711306001 : Int) * 16984241164963836235382862124921417475305214103893337885997624441114042336297758358104270219919494244158694218666672041624245481856616506502848675601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082F01LogP5 * (q11EdgeS005G007082F01LogY ^ 2)) = q11EdgeS005G007082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F01LogY ^ 2) 5 q11EdgeS005G007082F01LogP5 q11EdgeS005G007082F01LogP6 q11EdgeS005G007082F01LogP5_exact hBridge19
def q11EdgeS005G007082F01LogPositive : QI := ⟨((2337790894495 : Rat) / 1099511627776), ((2337790894497 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082F01LogPositive_exact : logPos q11EdgeS005G007082F01LogArgument q11EdgeS005G007082F01LogK = q11EdgeS005G007082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082F01LogArgument q11EdgeS005G007082F01LogK q11EdgeS005G007082F01LogDown q11EdgeS005G007082F01LogUp q11EdgeS005G007082F01LogY q11EdgeS005G007082F01LogH0 q11EdgeS005G007082F01LogP6 q11EdgeS005G007082F01LogPositive
    q11EdgeS005G007082F01LogDown_exact q11EdgeS005G007082F01LogUp_exact q11EdgeS005G007082F01LogY_exact q11EdgeS005G007082F01LogH0_exact q11EdgeS005G007082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F01LogDown = N3.frac (1152153727275) (1099511627776) := by simp only [q11EdgeS005G007082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082F01LogUp = N3.frac (288038431819) (274877906944) := by simp only [q11EdgeS005G007082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082F01LogY = N3.frac (52642099499) (2251665355051) := by simp only [q11EdgeS005G007082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082F01LogH0 = N3.frac (150775270247969579165332606874430527882300986574731279883680023529607970082666983993555480515144681638313570610949955047439804) (150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045) := by simp only [q11EdgeS005G007082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082F01LogP6 = N3.frac (452895932704561860032679250963177413780219200501222586882523574787911647402480173105087304635132452231928388843439108514711306001) (16984241164963836235382862124921417475305214103893337885997624441114042336297758358104270219919494244158694218666672041624245481856616506502848675601) := by simp only [q11EdgeS005G007082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1152153727275 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2251665355051 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2251665355051 ≤ (52642099499 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G007082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (52642099499 : Int) * (150775270247969579165332606874430527882300986574731279883680023529607970082666983993555480515144681638313570610949955047439804 : Int) * (339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295 : Int) = (7937126778382228989146596462512823247743182296332867234824300944924283933555170626670987980055002107184781314663589752516903427381058196 : Int) * 2251665355051 * 150747795679010062916591429282606335564449377900251234167203489635503419550685205144928203313163748647681166843063634164835045 := by decide +kernel
  have hBridge21 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogH0) = N3.frac (7937126778382228989146596462512823247743182296332867234824300944924283933555170626670987980055002107184781314663589752516903427381058196) (339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (7937126778382228989146596462512823247743182296332867234824300944924283933555170626670987980055002107184781314663589752516903427381058196 : Int) * (339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295 : Int) = (15874253556764457978293192925025646495486364592665734469648601889848567867110341253341975960110004214369562629327179505033806854762116392 : Int) * 1 * 339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogH0)) = N3.frac (15874253556764457978293192925025646495486364592665734469648601889848567867110341253341975960110004214369562629327179505033806854762116392) (339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (16984241164963836235382862124921417475305214103893337885997624441114042336297758358104270219919494244158694218666672041624245481856616506502848675601 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (38242827412980106178518371455431763795007310939834565452508350798543605579141737618256254408014273859909937100662633134424431753634660984788284013490050785810651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (52642099499 : Int) * (452895932704561860032679250963177413780219200501222586882523574787911647402480173105087304635132452231928388843439108514711306001 : Int) * (38242827412980106178518371455431763795007310939834565452508350798543605579141737618256254408014273859909937100662633134424431753634660984788284013490050785810651 : Int) = (23841392752125953607040812520756377001407792870815590089815978248198412764982366171972749673684366441437038870139083083779290675764877793499 : Int) * 2251665355051 * 16984241164963836235382862124921417475305214103893337885997624441114042336297758358104270219919494244158694218666672041624245481856616506502848675601 := by decide +kernel
  have hBridge31 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogP6) = N3.frac (23841392752125953607040812520756377001407792870815590089815978248198412764982366171972749673684366441437038870139083083779290675764877793499) (38242827412980106178518371455431763795007310939834565452508350798543605579141737618256254408014273859909937100662633134424431753634660984788284013490050785810651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2251665355051 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (52642099499 : Int) * (52642099499 : Int) * (5069996871136945891212601 : Int) = (2771190639662616051001 : Int) * 2251665355051 * 2251665355051 := by decide +kernel
  have hBridge36 : (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) = N3.frac (2771190639662616051001) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G007082F01LogY ^ 2) = (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogY) := pow_two q11EdgeS005G007082F01LogY
  have hBridge38 : (q11EdgeS005G007082F01LogY ^ 2) = N3.frac (2771190639662616051001) (5069996871136945891212601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5069996871136945891212601 - (2771190639662616051001 : Int) * 1) * (5069996871136945891212601 : Int) = (5067225680497283275161600 : Int) * 1 * 5069996871136945891212601 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G007082F01LogY ^ 2)) = N3.frac (5067225680497283275161600) (5069996871136945891212601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38242827412980106178518371455431763795007310939834565452508350798543605579141737618256254408014273859909937100662633134424431753634660984788284013490050785810651 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5069996871136945891212601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (38221924408884697775634216798036067863272586260167829146949373218176971874065461847553312607961906426687128431636826303649860645809889303588324231385261382041600 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5067225680497283275161600 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (23841392752125953607040812520756377001407792870815590089815978248198412764982366171972749673684366441437038870139083083779290675764877793499 : Int) * 5069996871136945891212601 * (38221924408884697775634216798036067863272586260167829146949373218176971874065461847553312607961906426687128431636826303649860645809889303588324231385261382041600 : Int) = (23841392752125953607040812520756377001407792870815590089815978248198412764982366171972749673684366441437038870139083083779290675764877793499 : Int) * 38242827412980106178518371455431763795007310939834565452508350798543605579141737618256254408014273859909937100662633134424431753634660984788284013490050785810651 * (5067225680497283275161600 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogP6) / ((1 : Rat) - (q11EdgeS005G007082F01LogY ^ 2))) = N3.frac (23841392752125953607040812520756377001407792870815590089815978248198412764982366171972749673684366441437038870139083083779290675764877793499) (38221924408884697775634216798036067863272586260167829146949373218176971874065461847553312607961906426687128431636826303649860645809889303588324231385261382041600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38221924408884697775634216798036067863272586260167829146949373218176971874065461847553312607961906426687128431636826303649860645809889303588324231385261382041600 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19110962204442348887817108399018033931636293130083914573474686609088485937032730923776656303980953213343564215818413151824930322904944651794162115692630691020800 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (23841392752125953607040812520756377001407792870815590089815978248198412764982366171972749673684366441437038870139083083779290675764877793499 : Int) * (19110962204442348887817108399018033931636293130083914573474686609088485937032730923776656303980953213343564215818413151824930322904944651794162115692630691020800 : Int) = (23841392752125953607040812520756377001407792870815590089815978248198412764982366171972749673684366441437038870139083083779290675764877793499 : Int) * 1 * 38221924408884697775634216798036067863272586260167829146949373218176971874065461847553312607961906426687128431636826303649860645809889303588324231385261382041600 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogP6) / ((1 : Rat) - (q11EdgeS005G007082F01LogY ^ 2)))) = N3.frac (23841392752125953607040812520756377001407792870815590089815978248198412764982366171972749673684366441437038870139083083779290675764877793499) (19110962204442348887817108399018033931636293130083914573474686609088485937032730923776656303980953213343564215818413151824930322904944651794162115692630691020800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G007082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G007082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G007082F01LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G007082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((288038431819 : Int) * 1099511627776 - (1152153727275 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G007082F01LogUp - q11EdgeS005G007082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1152153727275 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1152153727275 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1152153727275 : Int) = (1 : Int) * 1099511627776 * (1152153727275 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G007082F01LogUp - q11EdgeS005G007082F01LogDown) / q11EdgeS005G007082F01LogDown) = N3.frac (1) (1152153727275) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (19110962204442348887817108399018033931636293130083914573474686609088485937032730923776656303980953213343564215818413151824930322904944651794162115692630691020800 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((15874253556764457978293192925025646495486364592665734469648601889848567867110341253341975960110004214369562629327179505033806854762116392 : Int) * 19110962204442348887817108399018033931636293130083914573474686609088485937032730923776656303980953213343564215818413151824930322904944651794162115692630691020800 - (23841392752125953607040812520756377001407792870815590089815978248198412764982366171972749673684366441437038870139083083779290675764877793499 : Int) * 339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295) * (57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400 : Int) = (2681280842718739999206531061767052968438420018396078400223110954982860627887040323285863770343939655714632028873422899193973801865782388720607605741855426917743 : Int) * 339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295 * 19110962204442348887817108399018033931636293130083914573474686609088485937032730923776656303980953213343564215818413151824930322904944651794162115692630691020800 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogP6) / ((1 : Rat) - (q11EdgeS005G007082F01LogY ^ 2))))) = N3.frac (2681280842718739999206531061767052968438420018396078400223110954982860627887040323285863770343939655714632028873422899193973801865782388720607605741855426917743) (57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G007082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1093538028971234257954622749272424732111146533780131220253449627442654758665050368715857866515023415375341275166611470326896495222374610049867369596059648000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2681280842718739999206531061767052968438420018396078400223110954982860627887040323285863770343939655714632028873422899193973801865782388720607605741855426917743 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400) * (1093538028971234257954622749272424732111146533780131220253449627442654758665050368715857866515023415375341275166611470326896495222374610049867369596059648000000000000000000000 : Int) = (2325089778344931816866172553709281675832938135464729842880111468666339663976488579406962078790324031917427202191291530897592304776939846050390832944712728307196379929526737523 : Int) * 57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogP6) / ((1 : Rat) - (q11EdgeS005G007082F01LogY ^ 2))))) + ((q11EdgeS005G007082F01LogK : Rat) * L2.lo)) = N3.frac (2325089778344931816866172553709281675832938135464729842880111468666339663976488579406962078790324031917427202191291530897592304776939846050390832944712728307196379929526737523) (1093538028971234257954622749272424732111146533780131220253449627442654758665050368715857866515023415375341275166611470326896495222374610049867369596059648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (19110962204442348887817108399018033931636293130083914573474686609088485937032730923776656303980953213343564215818413151824930322904944651794162115692630691020800 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((15874253556764457978293192925025646495486364592665734469648601889848567867110341253341975960110004214369562629327179505033806854762116392 : Int) * 19110962204442348887817108399018033931636293130083914573474686609088485937032730923776656303980953213343564215818413151824930322904944651794162115692630691020800 + (23841392752125953607040812520756377001407792870815590089815978248198412764982366171972749673684366441437038870139083083779290675764877793499 : Int) * 339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295) * (57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400 : Int) = (2681280842718739999349579418279808690080664893520616662231557712207754168425936192775054246933833852746468526915529097842596035086616887223283349796444693678737 : Int) * 339433588880733796945288689214323352787387956983085268043197187789892005757718217332987534825038366640883135647532846618349675458772562295 * 19110962204442348887817108399018033931636293130083914573474686609088485937032730923776656303980953213343564215818413151824930322904944651794162115692630691020800 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogP6) / ((1 : Rat) - (q11EdgeS005G007082F01LogY ^ 2))))) = N3.frac (2681280842718739999349579418279808690080664893520616662231557712207754168425936192775054246933833852746468526915529097842596035086616887223283349796444693678737) (57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1152153727275 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2681280842718739999349579418279808690080664893520616662231557712207754168425936192775054246933833852746468526915529097842596035086616887223283349796444693678737 : Int) * 1152153727275 + (1 : Int) * 57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400) * (57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400 : Int) = (2681280842768501489727193443747095546492969166074972774154983198763058303656630820925710023122543460991347916497791726336730148684452699049208195069503601986193 : Int) * 57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400 * 1152153727275 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogP6) / ((1 : Rat) - (q11EdgeS005G007082F01LogY ^ 2))))) + ((q11EdgeS005G007082F01LogUp - q11EdgeS005G007082F01LogDown) / q11EdgeS005G007082F01LogDown)) = N3.frac (2681280842768501489727193443747095546492969166074972774154983198763058303656630820925710023122543460991347916497791726336730148684452699049208195069503601986193) (57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G007082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1093538028971234257954622749272424732111146533780131220253449627442654758665050368715857866515023415375341275166611470326896495222374610049867369596059648000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2681280842768501489727193443747095546492969166074972774154983198763058303656630820925710023122543460991347916497791726336730148684452699049208195069503601986193 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400) * (1093538028971234257954622749272424732111146533780131220253449627442654758665050368715857866515023415375341275166611470326896495222374610049867369596059648000000000000000000000 : Int) = (2325089778345880941978566143526710717085930825041261380495250454909605825073650114233653565648918895496046316005839973853808133191113659463915936747084567390574169599350072717 : Int) * 57332886613327046663451325197054101794908879390251743720424059827265457811098192771329968911942859640030692647455239455474790968714833955382486347077892073062400 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogP6) / ((1 : Rat) - (q11EdgeS005G007082F01LogY ^ 2))))) + ((q11EdgeS005G007082F01LogUp - q11EdgeS005G007082F01LogDown) / q11EdgeS005G007082F01LogDown)) + ((q11EdgeS005G007082F01LogK : Rat) * L2.hi)) = N3.frac (2325089778345880941978566143526710717085930825041261380495250454909605825073650114233653565648918895496046316005839973853808133191113659463915936747084567390574169599350072717) (1093538028971234257954622749272424732111146533780131220253449627442654758665050368715857866515023415375341275166611470326896495222374610049867369596059648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1093538028971234257954622749272424732111146533780131220253449627442654758665050368715857866515023415375341275166611470326896495222374610049867369596059648000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2337790894495 : Int) * 1093538028971234257954622749272424732111146533780131220253449627442654758665050368715857866515023415375341275166611470326896495222374610049867369596059648000000000000000000000 ≤ (2325089778344931816866172553709281675832938135464729842880111468666339663976488579406962078790324031917427202191291530897592304776939846050390832944712728307196379929526737523 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2325089778344931816866172553709281675832938135464729842880111468666339663976488579406962078790324031917427202191291530897592304776939846050390832944712728307196379929526737523 : Int) * 1099511627776 < ((2337790894495 : Int)+1) * 1093538028971234257954622749272424732111146533780131220253449627442654758665050368715857866515023415375341275166611470326896495222374610049867369596059648000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogP6) / ((1 : Rat) - (q11EdgeS005G007082F01LogY ^ 2))))) + ((q11EdgeS005G007082F01LogK : Rat) * L2.lo))) = N3.frac (2337790894495) 1099511627776 := root129_rdn_cert (2337790894495 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1093538028971234257954622749272424732111146533780131220253449627442654758665050368715857866515023415375341275166611470326896495222374610049867369596059648000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2337790894497 : Int)-1) * 1093538028971234257954622749272424732111146533780131220253449627442654758665050368715857866515023415375341275166611470326896495222374610049867369596059648000000000000000000000 < (2325089778345880941978566143526710717085930825041261380495250454909605825073650114233653565648918895496046316005839973853808133191113659463915936747084567390574169599350072717 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2325089778345880941978566143526710717085930825041261380495250454909605825073650114233653565648918895496046316005839973853808133191113659463915936747084567390574169599350072717 : Int) * 1099511627776 ≤ (2337790894497 : Int) * 1093538028971234257954622749272424732111146533780131220253449627442654758665050368715857866515023415375341275166611470326896495222374610049867369596059648000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogP6) / ((1 : Rat) - (q11EdgeS005G007082F01LogY ^ 2))))) + ((q11EdgeS005G007082F01LogUp - q11EdgeS005G007082F01LogDown) / q11EdgeS005G007082F01LogDown)) + ((q11EdgeS005G007082F01LogK : Rat) * L2.hi))) = N3.frac (2337790894497) 1099511627776 := root129_rup_cert (2337790894497 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G007082F01LogPositive.lo = N3.frac (2337790894495) (1099511627776) := by simp only [q11EdgeS005G007082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G007082F01LogPositive.hi = N3.frac (2337790894497) (1099511627776) := by simp only [q11EdgeS005G007082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2337790894495 : Int) * 1099511627776 = (2337790894495 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogP6) / ((1 : Rat) - (q11EdgeS005G007082F01LogY ^ 2))))) + ((q11EdgeS005G007082F01LogK : Rat) * L2.lo))) = q11EdgeS005G007082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2337790894497 : Int) * 1099511627776 = (2337790894497 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082F01LogY * q11EdgeS005G007082F01LogP6) / ((1 : Rat) - (q11EdgeS005G007082F01LogY ^ 2))))) + ((q11EdgeS005G007082F01LogUp - q11EdgeS005G007082F01LogDown) / q11EdgeS005G007082F01LogDown)) + ((q11EdgeS005G007082F01LogK : Rat) * L2.hi))) = q11EdgeS005G007082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G007082F01LogValue : QI := ⟨((2337790894495 : Rat) / 1099511627776), ((2337790894497 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082F01LogValue_exact : logI q11EdgeS005G007082F01LogArgument = q11EdgeS005G007082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082F01LogArgument q11EdgeS005G007082F01LogK q11EdgeS005G007082F01LogPositive q11EdgeS005G007082F01LogValue q11EdgeS005G007082F01LogK_exact q11EdgeS005G007082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F01LogArgument = N3.frac (127779649712638606588195261559395579481) (15242671976633564975087412762025000000) := by simp only [q11EdgeS005G007082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15242671976633564975087412762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15242671976633564975087412762025000000 < (127779649712638606588195261559395579481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082F01LogPositive.lo = N3.frac (2337790894495) (1099511627776) := by simp only [q11EdgeS005G007082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082F01LogPositive.hi = N3.frac (2337790894497) (1099511627776) := by simp only [q11EdgeS005G007082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082F01LogValue.lo = N3.frac (2337790894495) (1099511627776) := by simp only [q11EdgeS005G007082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082F01LogValue.hi = N3.frac (2337790894497) (1099511627776) := by simp only [q11EdgeS005G007082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2337790894495 : Int) * 1099511627776 = (2337790894495 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082F01LogPositive.lo = q11EdgeS005G007082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2337790894497 : Int) * 1099511627776 = (2337790894497 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082F01LogPositive.hi = q11EdgeS005G007082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082F01AtanMagnitude : Rat := ((10383070894457867941 : Rat) / 4468947137000000000)
def q11EdgeS005G007082F01AtanReduced : Rat := ((4468947137000000000 : Rat) / 10383070894457867941)
def q11EdgeS005G007082F01AtanRatio : Rat := ((-1445176620457867941 : Rat) / 25235088925915735882)
def q11EdgeS005G007082F01AtanDown : Rat := ((-31483711095 : Rat) / 549755813888)
def q11EdgeS005G007082F01AtanUp : Rat := ((-62967422189 : Rat) / 1099511627776)
def q11EdgeS005G007082F01AtanIndex : Nat := 2
theorem q11EdgeS005G007082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082F01AtanArgument = q11EdgeS005G007082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082F01AtanArgument = N3.frac (10383070894457867941) (4468947137000000000) := by simp only [q11EdgeS005G007082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4468947137000000000 ≤ (10383070894457867941 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082F01AtanMagnitude = N3.frac (10383070894457867941) (4468947137000000000) := by simp only [q11EdgeS005G007082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10383070894457867941 : Int) * 4468947137000000000 = (10383070894457867941 : Int) * 4468947137000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082F01AtanArgument = q11EdgeS005G007082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082F01AtanMagnitude = q11EdgeS005G007082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G007082F01AtanMagnitude = N3.frac (10383070894457867941) (4468947137000000000) := by simp only [q11EdgeS005G007082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4468947137000000000 < (10383070894457867941 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G007082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4468947137000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10383070894457867941 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10383070894457867941 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4468947137000000000 * (10383070894457867941 : Int) = (4468947137000000000 : Int) * 1 * (10383070894457867941 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G007082F01AtanMagnitude) = N3.frac (4468947137000000000) (10383070894457867941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G007082F01AtanReduced = N3.frac (4468947137000000000) (10383070894457867941) := by simp only [q11EdgeS005G007082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (10383070894457867941 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (10383070894457867941 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4468947137000000000 : Int) * 10383070894457867941 = (4468947137000000000 : Int) * 10383070894457867941 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G007082F01AtanMagnitude) = q11EdgeS005G007082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G007082F01AtanIndex_exact : atIdx q11EdgeS005G007082F01AtanReduced = q11EdgeS005G007082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G007082F01AtanReduced = N3.frac (4468947137000000000) (10383070894457867941) := by simp only [q11EdgeS005G007082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (10383070894457867941 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 10383070894457867941 ≤ (4468947137000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (10383070894457867941 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 10383070894457867941 ≤ (4468947137000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (10383070894457867941 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (4468947137000000000 : Int) * 8 < (5 : Int) * 10383070894457867941 := by decide +kernel
  have hBridge37 : q11EdgeS005G007082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G007082F01AtanIndex]
theorem q11EdgeS005G007082F01AtanRatio_exact : (q11EdgeS005G007082F01AtanReduced - (q11EdgeS005G007082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082F01AtanReduced * ((q11EdgeS005G007082F01AtanIndex : Rat) / 4)) = q11EdgeS005G007082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G007082F01AtanReduced = N3.frac (4468947137000000000) (10383070894457867941) := by simp only [q11EdgeS005G007082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G007082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G007082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G007082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10383070894457867941 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20766141788915735882 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4468947137000000000 : Int) * 2 - (1 : Int) * 10383070894457867941) * (20766141788915735882 : Int) = (-1445176620457867941 : Int) * 10383070894457867941 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082F01AtanReduced - ((q11EdgeS005G007082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1445176620457867941) (20766141788915735882) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10383070894457867941 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10383070894457867941 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4468947137000000000 : Int) * (1 : Int) * (10383070894457867941 : Int) = (2234473568500000000 : Int) * 10383070894457867941 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082F01AtanReduced * ((q11EdgeS005G007082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2234473568500000000) (10383070894457867941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10383070894457867941 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10383070894457867941 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 10383070894457867941 + (2234473568500000000 : Int) * 1) * (10383070894457867941 : Int) = (12617544462957867941 : Int) * 1 * 10383070894457867941 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082F01AtanReduced * ((q11EdgeS005G007082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12617544462957867941) (10383070894457867941) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20766141788915735882 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10383070894457867941 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25235088925915735882 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12617544462957867941 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1445176620457867941 : Int) * 10383070894457867941 * (25235088925915735882 : Int) = (-1445176620457867941 : Int) * 20766141788915735882 * (12617544462957867941 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082F01AtanReduced - ((q11EdgeS005G007082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082F01AtanReduced * ((q11EdgeS005G007082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1445176620457867941) (25235088925915735882) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082F01AtanRatio = N3.frac (-1445176620457867941) (25235088925915735882) := by simp only [q11EdgeS005G007082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (25235088925915735882 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (25235088925915735882 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1445176620457867941 : Int) * 25235088925915735882 = (-1445176620457867941 : Int) * 25235088925915735882 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082F01AtanReduced - ((q11EdgeS005G007082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082F01AtanReduced * ((q11EdgeS005G007082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082F01AtanDown_exact : rdn q11EdgeS005G007082F01AtanRatio = q11EdgeS005G007082F01AtanDown := by
  have hBridge1 : q11EdgeS005G007082F01AtanRatio = N3.frac (-1445176620457867941) (25235088925915735882) := by simp only [q11EdgeS005G007082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (25235088925915735882 : Nat) := by decide +kernel
  have hInt3 : (-62967422190 : Int) * 25235088925915735882 ≤ (-1445176620457867941 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1445176620457867941 : Int) * 1099511627776 < ((-62967422190 : Int)+1) * 25235088925915735882 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082F01AtanRatio) = N3.frac (-62967422190) 1099511627776 := root129_rdn_cert (-62967422190 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-62967422190 : Int) * 549755813888 = (-31483711095 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082F01AtanRatio) = q11EdgeS005G007082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082F01AtanUp_exact : rup q11EdgeS005G007082F01AtanRatio = q11EdgeS005G007082F01AtanUp := by
  have hBridge1 : q11EdgeS005G007082F01AtanRatio = N3.frac (-1445176620457867941) (25235088925915735882) := by simp only [q11EdgeS005G007082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (25235088925915735882 : Nat) := by decide +kernel
  have hInt3 : ((-62967422189 : Int)-1) * 25235088925915735882 < (-1445176620457867941 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1445176620457867941 : Int) * 1099511627776 ≤ (-62967422189 : Int) * 25235088925915735882 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082F01AtanRatio) = N3.frac (-62967422189) 1099511627776 := root129_rup_cert (-62967422189 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082F01AtanUp = N3.frac (-62967422189) (1099511627776) := by simp only [q11EdgeS005G007082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-62967422189 : Int) * 1099511627776 = (-62967422189 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082F01AtanRatio) = q11EdgeS005G007082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082F01AtanH0 : Rat := ((193961227737798386723447151866036611279750914372477021146831782165287237438155801170970441982832518738197209628450123273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS005G007082F01AtanH1 : Rat := ((641203555263818307567413603011680487455812261673576978668983809259873984708013697644724580467797 : Rat) / (231 * 2 ^ 312))
def q11EdgeS005G007082F01AtanH2 : Rat := ((2120770721235411170220320565962487770521035796252925895566628376852929293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G007082F01AtanH3 : Rat := ((1002226187783886789837910127125492772114205248871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G007082F01AtanH4 : Rat := ((3315624987361409395550759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G007082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082F01AtanP1 : Rat := ((991224064313426099025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G007082F01AtanP2 : Rat := ((982525145674027079376689794750029105950625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G007082F01AtanP3 : Rat := ((973902568185150164468393206970699625404694643523312808010640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G007082F01AtanP4 : Rat := ((965355661881768133251329804146655657387554890297831629340383870615593861784937890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G007082F01AtanP5 : Rat := ((956883762678423755822376138645092763131687333079019089871628127552055379914996339365888106560505869140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G007082F01AtanP6 : Rat := ((948486212317631065317061581607712786270154459179530038569099266300828997276512486398900430698775040899325364695363222900390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G007082F01AtanH6_exact : hsum (-q11EdgeS005G007082F01AtanDown ^ 2) 6 0 = q11EdgeS005G007082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge8 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (-991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082F01AtanH5_exact : hsum (-q11EdgeS005G007082F01AtanDown ^ 2) 5 1 = q11EdgeS005G007082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge8 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (-991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-991224064313426099025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH6)) = q11EdgeS005G007082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F01AtanDown ^ 2) 5 0 q11EdgeS005G007082F01AtanH6 q11EdgeS005G007082F01AtanH5 q11EdgeS005G007082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5887ac5bc82f221e : q11EdgeS005G007082F01AtanH4 = N3.frac (3315624987361409395550759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanH4_exact : hsum (-q11EdgeS005G007082F01AtanDown ^ 2) 4 2 = q11EdgeS005G007082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge8 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (-991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F01AtanH4 = N3.frac (3315624987361409395550759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5887ac5bc82f221e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-991224064313426099025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-991224064313426099025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH5) = N3.frac (-991224064313426099025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-991224064313426099025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315624987361409395550759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH5)) = N3.frac (3315624987361409395550759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315624987361409395550759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315624987361409395550759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH5)) = q11EdgeS005G007082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F01AtanDown ^ 2) 4 1 q11EdgeS005G007082F01AtanH5 q11EdgeS005G007082F01AtanH4 q11EdgeS005G007082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b2045a4cfc0e0e7d : q11EdgeS005G007082F01AtanH3 = N3.frac (1002226187783886789837910127125492772114205248871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanH3_exact : hsum (-q11EdgeS005G007082F01AtanDown ^ 2) 3 3 = q11EdgeS005G007082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge8 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (-991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F01AtanH3 = N3.frac (1002226187783886789837910127125492772114205248871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b2045a4cfc0e0e7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F01AtanH4 = N3.frac (3315624987361409395550759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5887ac5bc82f221e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-991224064313426099025 : Int) * (3315624987361409395550759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-365169697301280918160456480993114842749767775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH4) = N3.frac (-365169697301280918160456480993114842749767775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-365169697301280918160456480993114842749767775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002226187783886789837910127125492772114205248871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH4)) = N3.frac (1002226187783886789837910127125492772114205248871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002226187783886789837910127125492772114205248871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002226187783886789837910127125492772114205248871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH4)) = q11EdgeS005G007082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F01AtanDown ^ 2) 3 2 q11EdgeS005G007082F01AtanH4 q11EdgeS005G007082F01AtanH3 q11EdgeS005G007082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a5092ba34506491a : q11EdgeS005G007082F01AtanH2 = N3.frac (2120770721235411170220320565962487770521035796252925895566628376852929293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanH2_exact : hsum (-q11EdgeS005G007082F01AtanDown ^ 2) 2 4 = q11EdgeS005G007082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge8 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (-991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F01AtanH2 = N3.frac (2120770721235411170220320565962487770521035796252925895566628376852929293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a5092ba34506491a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F01AtanH3 = N3.frac (1002226187783886789837910127125492772114205248871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b2045a4cfc0e0e7d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-991224064313426099025 : Int) * (1002226187783886789837910127125492772114205248871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-993430715216495261916847923767213766781153435110632684685816815450775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH3) = N3.frac (-993430715216495261916847923767213766781153435110632684685816815450775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-993430715216495261916847923767213766781153435110632684685816815450775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120770721235411170220320565962487770521035796252925895566628376852929293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH3)) = N3.frac (2120770721235411170220320565962487770521035796252925895566628376852929293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120770721235411170220320565962487770521035796252925895566628376852929293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120770721235411170220320565962487770521035796252925895566628376852929293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH3)) = q11EdgeS005G007082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F01AtanDown ^ 2) 2 3 q11EdgeS005G007082F01AtanH3 q11EdgeS005G007082F01AtanH2 q11EdgeS005G007082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aea4976ae95f6300 : q11EdgeS005G007082F01AtanH1 = N3.frac (641203555263818307567413603011680487455812261673576978668983809259873984708013697644724580467797) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanH1_exact : hsum (-q11EdgeS005G007082F01AtanDown ^ 2) 1 5 = q11EdgeS005G007082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge8 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (-991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F01AtanH1 = N3.frac (641203555263818307567413603011680487455812261673576978668983809259873984708013697644724580467797) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aea4976ae95f6300
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F01AtanH2 = N3.frac (2120770721235411170220320565962487770521035796252925895566628376852929293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a5092ba34506491a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-991224064313426099025 : Int) * (2120770721235411170220320565962487770521035796252925895566628376852929293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-420431794755976050988006515710036504844152647169995763883266447634347395648197597289828247865 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH2) = N3.frac (-420431794755976050988006515710036504844152647169995763883266447634347395648197597289828247865) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-420431794755976050988006515710036504844152647169995763883266447634347395648197597289828247865 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641203555263818307567413603011680487455812261673576978668983809259873984708013697644724580467797 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH2)) = N3.frac (641203555263818307567413603011680487455812261673576978668983809259873984708013697644724580467797) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641203555263818307567413603011680487455812261673576978668983809259873984708013697644724580467797 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641203555263818307567413603011680487455812261673576978668983809259873984708013697644724580467797 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH2)) = q11EdgeS005G007082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F01AtanDown ^ 2) 1 4 q11EdgeS005G007082F01AtanH2 q11EdgeS005G007082F01AtanH1 q11EdgeS005G007082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5cd884b340f68f06 : q11EdgeS005G007082F01AtanH0 = N3.frac (193961227737798386723447151866036611279750914372477021146831782165287237438155801170970441982832518738197209628450123273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanH0_exact : hsum (-q11EdgeS005G007082F01AtanDown ^ 2) 0 6 = q11EdgeS005G007082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge8 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (-991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082F01AtanH0 = N3.frac (193961227737798386723447151866036611279750914372477021146831782165287237438155801170970441982832518738197209628450123273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5cd884b340f68f06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082F01AtanH1 = N3.frac (641203555263818307567413603011680487455812261673576978668983809259873984708013697644724580467797) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aea4976ae95f6300
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-991224064313426099025 : Int) * (641203555263818307567413603011680487455812261673576978668983809259873984708013697644724580467797 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-211858798033606834663957747471117551682040752376700032817407730835679451782452722079062121240345539697853107781865975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH1) = N3.frac (-211858798033606834663957747471117551682040752376700032817407730835679451782452722079062121240345539697853107781865975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-211858798033606834663957747471117551682040752376700032817407730835679451782452722079062121240345539697853107781865975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193961227737798386723447151866036611279750914372477021146831782165287237438155801170970441982832518738197209628450123273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH1)) = N3.frac (193961227737798386723447151866036611279750914372477021146831782165287237438155801170970441982832518738197209628450123273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193961227737798386723447151866036611279750914372477021146831782165287237438155801170970441982832518738197209628450123273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193961227737798386723447151866036611279750914372477021146831782165287237438155801170970441982832518738197209628450123273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082F01AtanDown ^ 2)) * q11EdgeS005G007082F01AtanH1)) = q11EdgeS005G007082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082F01AtanDown ^ 2) 0 5 q11EdgeS005G007082F01AtanH1 q11EdgeS005G007082F01AtanH0 q11EdgeS005G007082F01AtanH1_exact hBridge33
theorem q11EdgeS005G007082F01AtanP0_exact : (q11EdgeS005G007082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G007082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca2e9c76032a25f3 : q11EdgeS005G007082F01AtanP1 = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanP1_exact : (q11EdgeS005G007082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G007082F01AtanP1 = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca2e9c76032a25f3
  have hBridge2 : q11EdgeS005G007082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge10 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (991224064313426099025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F01AtanP0 * (q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (991224064313426099025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (991224064313426099025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F01AtanP0 * (q11EdgeS005G007082F01AtanDown ^ 2)) = q11EdgeS005G007082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F01AtanDown ^ 2) 0 q11EdgeS005G007082F01AtanP0 q11EdgeS005G007082F01AtanP1 q11EdgeS005G007082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_66a293f158a6db60 : q11EdgeS005G007082F01AtanP2 = N3.frac (982525145674027079376689794750029105950625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanP2_exact : (q11EdgeS005G007082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G007082F01AtanP2 = N3.frac (982525145674027079376689794750029105950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_66a293f158a6db60
  have hBridge2 : q11EdgeS005G007082F01AtanP1 = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca2e9c76032a25f3
  have hBridge3 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge10 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (991224064313426099025 : Int) * (991224064313426099025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (982525145674027079376689794750029105950625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F01AtanP1 * (q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (982525145674027079376689794750029105950625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (982525145674027079376689794750029105950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (982525145674027079376689794750029105950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F01AtanP1 * (q11EdgeS005G007082F01AtanDown ^ 2)) = q11EdgeS005G007082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F01AtanDown ^ 2) 1 q11EdgeS005G007082F01AtanP1 q11EdgeS005G007082F01AtanP2 q11EdgeS005G007082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d07d558e081e1bac : q11EdgeS005G007082F01AtanP3 = N3.frac (973902568185150164468393206970699625404694643523312808010640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanP3_exact : (q11EdgeS005G007082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G007082F01AtanP3 = N3.frac (973902568185150164468393206970699625404694643523312808010640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d07d558e081e1bac
  have hBridge2 : q11EdgeS005G007082F01AtanP2 = N3.frac (982525145674027079376689794750029105950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_66a293f158a6db60
  have hBridge3 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge10 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (982525145674027079376689794750029105950625 : Int) * (991224064313426099025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (973902568185150164468393206970699625404694643523312808010640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F01AtanP2 * (q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (973902568185150164468393206970699625404694643523312808010640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (973902568185150164468393206970699625404694643523312808010640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (973902568185150164468393206970699625404694643523312808010640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F01AtanP2 * (q11EdgeS005G007082F01AtanDown ^ 2)) = q11EdgeS005G007082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F01AtanDown ^ 2) 2 q11EdgeS005G007082F01AtanP2 q11EdgeS005G007082F01AtanP3 q11EdgeS005G007082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e7a72022c4246c92 : q11EdgeS005G007082F01AtanP4 = N3.frac (965355661881768133251329804146655657387554890297831629340383870615593861784937890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanP4_exact : (q11EdgeS005G007082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G007082F01AtanP4 = N3.frac (965355661881768133251329804146655657387554890297831629340383870615593861784937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e7a72022c4246c92
  have hBridge2 : q11EdgeS005G007082F01AtanP3 = N3.frac (973902568185150164468393206970699625404694643523312808010640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d07d558e081e1bac
  have hBridge3 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge10 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (973902568185150164468393206970699625404694643523312808010640625 : Int) * (991224064313426099025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (965355661881768133251329804146655657387554890297831629340383870615593861784937890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F01AtanP3 * (q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (965355661881768133251329804146655657387554890297831629340383870615593861784937890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (965355661881768133251329804146655657387554890297831629340383870615593861784937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (965355661881768133251329804146655657387554890297831629340383870615593861784937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F01AtanP3 * (q11EdgeS005G007082F01AtanDown ^ 2)) = q11EdgeS005G007082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F01AtanDown ^ 2) 3 q11EdgeS005G007082F01AtanP3 q11EdgeS005G007082F01AtanP4 q11EdgeS005G007082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7528f1706d5e9e0d : q11EdgeS005G007082F01AtanP5 = N3.frac (956883762678423755822376138645092763131687333079019089871628127552055379914996339365888106560505869140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanP5_exact : (q11EdgeS005G007082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G007082F01AtanP5 = N3.frac (956883762678423755822376138645092763131687333079019089871628127552055379914996339365888106560505869140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7528f1706d5e9e0d
  have hBridge2 : q11EdgeS005G007082F01AtanP4 = N3.frac (965355661881768133251329804146655657387554890297831629340383870615593861784937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e7a72022c4246c92
  have hBridge3 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge10 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (965355661881768133251329804146655657387554890297831629340383870615593861784937890625 : Int) * (991224064313426099025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (956883762678423755822376138645092763131687333079019089871628127552055379914996339365888106560505869140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F01AtanP4 * (q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (956883762678423755822376138645092763131687333079019089871628127552055379914996339365888106560505869140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (956883762678423755822376138645092763131687333079019089871628127552055379914996339365888106560505869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (956883762678423755822376138645092763131687333079019089871628127552055379914996339365888106560505869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F01AtanP4 * (q11EdgeS005G007082F01AtanDown ^ 2)) = q11EdgeS005G007082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F01AtanDown ^ 2) 4 q11EdgeS005G007082F01AtanP4 q11EdgeS005G007082F01AtanP5 q11EdgeS005G007082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0993b53bdf61d504 : q11EdgeS005G007082F01AtanP6 = N3.frac (948486212317631065317061581607712786270154459179530038569099266300828997276512486398900430698775040899325364695363222900390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanP6_exact : (q11EdgeS005G007082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G007082F01AtanP6 = N3.frac (948486212317631065317061581607712786270154459179530038569099266300828997276512486398900430698775040899325364695363222900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0993b53bdf61d504
  have hBridge2 : q11EdgeS005G007082F01AtanP5 = N3.frac (956883762678423755822376138645092763131687333079019089871628127552055379914996339365888106560505869140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7528f1706d5e9e0d
  have hBridge3 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31483711095 : Int) * (-31483711095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (991224064313426099025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082F01AtanDown ^ 2) = (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanDown) := pow_two q11EdgeS005G007082F01AtanDown
  have hBridge10 : (q11EdgeS005G007082F01AtanDown ^ 2) = N3.frac (991224064313426099025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (956883762678423755822376138645092763131687333079019089871628127552055379914996339365888106560505869140625 : Int) * (991224064313426099025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (948486212317631065317061581607712786270154459179530038569099266300828997276512486398900430698775040899325364695363222900390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082F01AtanP5 * (q11EdgeS005G007082F01AtanDown ^ 2)) = N3.frac (948486212317631065317061581607712786270154459179530038569099266300828997276512486398900430698775040899325364695363222900390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (948486212317631065317061581607712786270154459179530038569099266300828997276512486398900430698775040899325364695363222900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (948486212317631065317061581607712786270154459179530038569099266300828997276512486398900430698775040899325364695363222900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082F01AtanP5 * (q11EdgeS005G007082F01AtanDown ^ 2)) = q11EdgeS005G007082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082F01AtanDown ^ 2) 5 q11EdgeS005G007082F01AtanP5 q11EdgeS005G007082F01AtanP6 q11EdgeS005G007082F01AtanP5_exact hBridge19
def q11EdgeS005G007082F01AtanSeries : QI := ⟨((-23992961496477084806149808468886384291817847551268481839134134816447297499788683959887503326097478996584327504635965060844901706992530536485784935535225195 : Rat) / (1001 * 2 ^ 507)), ((-23992961496095626313517883353643095460473294356046744768778445642165897988012928762657515333654025655697008002842420135896078297967644164143997529090938517 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS005G007082F01AtanShifted : QI := ⟨((81284937543590756102523156965431230505924122089138208306372093195862362626869544971417253318636168994887935001259845306501634015578386030121287449152859571905504447636121 : Rat) / (477313995361328125 * 2 ^ 507)), ((16256987508754529937264440706579193269236124768464778472962927920937151987532366784051804070968024307462942676157490298940350246155455189605805836835557521684828695388027 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G007082F01AtanPositive : QI := ⟨((46572257767017217377115357003559148899083734210300213274779537157927369372560682403797061889589395808332079095755088624698509387795640989341415766839070690509954615517317 : Rat) / (95462799072265625 * 2 ^ 507)), ((232861288835267980470375790080897698967231326029334097463397623155518687732638906125134275559529678907524110309236347059894579916753903834060690464789871112617722976066919 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G007082F01AtanValue : QI := ⟨((1280221608447 : Rat) / 1099511627776), ((1280221608449 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_acb91afd6e55a957 : q11EdgeS005G007082F01AtanSeries.lo = N3.frac (-23992961496477084806149808468886384291817847551268481839134134816447297499788683959887503326097478996584327504635965060844901706992530536485784935535225195) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87d96c23eb7a77ef : q11EdgeS005G007082F01AtanSeries.hi = N3.frac (-23992961496095626313517883353643095460473294356046744768778445642165897988012928762657515333654025655697008002842420135896078297967644164143997529090938517) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanSeries_exact : atser q11EdgeS005G007082F01AtanRatio = q11EdgeS005G007082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082F01AtanRatio q11EdgeS005G007082F01AtanDown q11EdgeS005G007082F01AtanUp q11EdgeS005G007082F01AtanH0 q11EdgeS005G007082F01AtanP6 q11EdgeS005G007082F01AtanSeries
    q11EdgeS005G007082F01AtanDown_exact q11EdgeS005G007082F01AtanUp_exact q11EdgeS005G007082F01AtanH0_exact q11EdgeS005G007082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F01AtanDown = N3.frac (-31483711095) (549755813888) := by simp only [q11EdgeS005G007082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082F01AtanUp = N3.frac (-62967422189) (1099511627776) := by simp only [q11EdgeS005G007082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082F01AtanH0 = N3.frac (193961227737798386723447151866036611279750914372477021146831782165287237438155801170970441982832518738197209628450123273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5cd884b340f68f06
  have hBridge7 : q11EdgeS005G007082F01AtanP6 = N3.frac (948486212317631065317061581607712786270154459179530038569099266300828997276512486398900430698775040899325364695363222900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0993b53bdf61d504
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-31483711095 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-31483711095 : Int) * (193961227737798386723447151866036611279750914372477021146831782165287237438155801170970441982832518738197209628450123273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-6106619257728344818958093791850886812224496011665149753313057404255876921193565173665096096171957969724574889077275973744267813935 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanH0) = N3.frac (-6106619257728344818958093791850886812224496011665149753313057404255876921193565173665096096171957969724574889077275973744267813935) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G007082F01AtanDown) = N3.frac (31483711095) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31483711095) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31483711095 : Int) * (948486212317631065317061581607712786270154459179530038569099266300828997276512486398900430698775040899325364695363222900390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (29861865886199126835239441409660994986667025613834294472183728494591769509252260950943098085791302358071168762474328395883986400146484375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G007082F01AtanDown) * q11EdgeS005G007082F01AtanP6) = N3.frac (29861865886199126835239441409660994986667025613834294472183728494591769509252260950943098085791302358071168762474328395883986400146484375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (29861865886199126835239441409660994986667025613834294472183728494591769509252260950943098085791302358071168762474328395883986400146484375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (29861865886199126835239441409660994986667025613834294472183728494591769509252260950943098085791302358071168762474328395883986400146484375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G007082F01AtanDown) * q11EdgeS005G007082F01AtanP6) / (13 : Rat)) = N3.frac (29861865886199126835239441409660994986667025613834294472183728494591769509252260950943098085791302358071168762474328395883986400146484375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-6106619257728344818958093791850886812224496011665149753313057404255876921193565173665096096171957969724574889077275973744267813935 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (29861865886199126835239441409660994986667025613834294472183728494591769509252260950943098085791302358071168762474328395883986400146484375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-23992961496477084806149808468886384291817847551268481839134134816447297499788683959887503326097478996584327504635965060844901706992530536485784935535225195 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanH0) - (((-q11EdgeS005G007082F01AtanDown) * q11EdgeS005G007082F01AtanP6) / (13 : Rat))) = N3.frac (-23992961496477084806149808468886384291817847551268481839134134816447297499788683959887503326097478996584327504635965060844901706992530536485784935535225195) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-6106619257728344818958093791850886812224496011665149753313057404255876921193565173665096096171957969724574889077275973744267813935 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (29861865886199126835239441409660994986667025613834294472183728494591769509252260950943098085791302358071168762474328395883986400146484375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-23992961496477080207422461994220851664943870463475253892412190285965948783494495792754998901249292551347222292775401917884912285945957570351879312976631445 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanH0) + (((-q11EdgeS005G007082F01AtanDown) * q11EdgeS005G007082F01AtanP6) / (13 : Rat))) = N3.frac (-23992961496477080207422461994220851664943870463475253892412190285965948783494495792754998901249292551347222292775401917884912285945957570351879312976631445) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-62967422189 : Int) * 549755813888 - (-31483711095 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G007082F01AtanUp - q11EdgeS005G007082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-23992961496477080207422461994220851664943870463475253892412190285965948783494495792754998901249292551347222292775401917884912285945957570351879312976631445 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-23992961496095626313517883353643095460473294356046744768778445642165897988012928762657515333654025655697008002842420135896078297967644164143997529090938517 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanH0) + (((-q11EdgeS005G007082F01AtanDown) * q11EdgeS005G007082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G007082F01AtanUp - q11EdgeS005G007082F01AtanDown)) = N3.frac (-23992961496095626313517883353643095460473294356046744768778445642165897988012928762657515333654025655697008002842420135896078297967644164143997529090938517) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G007082F01AtanSeries.lo = N3.frac (-23992961496477084806149808468886384291817847551268481839134134816447297499788683959887503326097478996584327504635965060844901706992530536485784935535225195) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acb91afd6e55a957
  have hBridge53 : q11EdgeS005G007082F01AtanSeries.hi = N3.frac (-23992961496095626313517883353643095460473294356046744768778445642165897988012928762657515333654025655697008002842420135896078297967644164143997529090938517) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87d96c23eb7a77ef
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-23992961496477084806149808468886384291817847551268481839134134816447297499788683959887503326097478996584327504635965060844901706992530536485784935535225195 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-23992961496477084806149808468886384291817847551268481839134134816447297499788683959887503326097478996584327504635965060844901706992530536485784935535225195 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanH0) - (((-q11EdgeS005G007082F01AtanDown) * q11EdgeS005G007082F01AtanP6) / (13 : Rat))) = q11EdgeS005G007082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-23992961496095626313517883353643095460473294356046744768778445642165897988012928762657515333654025655697008002842420135896078297967644164143997529090938517 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-23992961496095626313517883353643095460473294356046744768778445642165897988012928762657515333654025655697008002842420135896078297967644164143997529090938517 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G007082F01AtanDown * q11EdgeS005G007082F01AtanH0) + (((-q11EdgeS005G007082F01AtanDown) * q11EdgeS005G007082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G007082F01AtanUp - q11EdgeS005G007082F01AtanDown)) = q11EdgeS005G007082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3eb4fb90a1740caf : q11EdgeS005G007082F01AtanShifted.lo = N3.frac (81284937543590756102523156965431230505924122089138208306372093195862362626869544971417253318636168994887935001259845306501634015578386030121287449152859571905504447636121) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ef7b4c4dc6d8a41 : q11EdgeS005G007082F01AtanShifted.hi = N3.frac (16256987508754529937264440706579193269236124768464778472962927920937151987532366784051804070968024307462942676157490298940350246155455189605805836835557521684828695388027) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanShifted_exact : atanS q11EdgeS005G007082F01AtanReduced = q11EdgeS005G007082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082F01AtanReduced q11EdgeS005G007082F01AtanRatio q11EdgeS005G007082F01AtanIndex q11EdgeS005G007082F01AtanSeries q11EdgeS005G007082F01AtanShifted
    q11EdgeS005G007082F01AtanIndex_exact q11EdgeS005G007082F01AtanRatio_exact q11EdgeS005G007082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082F01AtanSeries.lo = N3.frac (-23992961496477084806149808468886384291817847551268481839134134816447297499788683959887503326097478996584327504635965060844901706992530536485784935535225195) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acb91afd6e55a957
  have hBridge9 : q11EdgeS005G007082F01AtanSeries.hi = N3.frac (-23992961496095626313517883353643095460473294356046744768778445642165897988012928762657515333654025655697008002842420135896078297967644164143997529090938517) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87d96c23eb7a77ef
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-23992961496477084806149808468886384291817847551268481839134134816447297499788683959887503326097478996584327504635965060844901706992530536485784935535225195 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (81284937543590756102523156965431230505924122089138208306372093195862362626869544971417253318636168994887935001259845306501634015578386030121287449152859571905504447636121 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G007082F01AtanSeries.lo) = N3.frac (81284937543590756102523156965431230505924122089138208306372093195862362626869544971417253318636168994887935001259845306501634015578386030121287449152859571905504447636121) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-23992961496095626313517883353643095460473294356046744768778445642165897988012928762657515333654025655697008002842420135896078297967644164143997529090938517 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (16256987508754529937264440706579193269236124768464778472962927920937151987532366784051804070968024307462942676157490298940350246155455189605805836835557521684828695388027 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G007082F01AtanSeries.hi) = N3.frac (16256987508754529937264440706579193269236124768464778472962927920937151987532366784051804070968024307462942676157490298940350246155455189605805836835557521684828695388027) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082F01AtanShifted.lo = N3.frac (81284937543590756102523156965431230505924122089138208306372093195862362626869544971417253318636168994887935001259845306501634015578386030121287449152859571905504447636121) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3eb4fb90a1740caf
  have hBridge21 : q11EdgeS005G007082F01AtanShifted.hi = N3.frac (16256987508754529937264440706579193269236124768464778472962927920937151987532366784051804070968024307462942676157490298940350246155455189605805836835557521684828695388027) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ef7b4c4dc6d8a41
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (81284937543590756102523156965431230505924122089138208306372093195862362626869544971417253318636168994887935001259845306501634015578386030121287449152859571905504447636121 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (81284937543590756102523156965431230505924122089138208306372093195862362626869544971417253318636168994887935001259845306501634015578386030121287449152859571905504447636121 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G007082F01AtanSeries.lo) = q11EdgeS005G007082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (16256987508754529937264440706579193269236124768464778472962927920937151987532366784051804070968024307462942676157490298940350246155455189605805836835557521684828695388027 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (16256987508754529937264440706579193269236124768464778472962927920937151987532366784051804070968024307462942676157490298940350246155455189605805836835557521684828695388027 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G007082F01AtanSeries.hi) = q11EdgeS005G007082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e07a33bb89863a3b : q11EdgeS005G007082F01AtanPositive.lo = N3.frac (46572257767017217377115357003559148899083734210300213274779537157927369372560682403797061889589395808332079095755088624698509387795640989341415766839070690509954615517317) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f45786f611ff7c4a : q11EdgeS005G007082F01AtanPositive.hi = N3.frac (232861288835267980470375790080897698967231326029334097463397623155518687732638906125134275559529678907524110309236347059894579916753903834060690464789871112617722976066919) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082F01AtanPositive_exact : atanP q11EdgeS005G007082F01AtanMagnitude = q11EdgeS005G007082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082F01AtanMagnitude q11EdgeS005G007082F01AtanReduced q11EdgeS005G007082F01AtanShifted q11EdgeS005G007082F01AtanPositive
    q11EdgeS005G007082F01AtanReduced_exact q11EdgeS005G007082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F01AtanMagnitude = N3.frac (10383070894457867941) (4468947137000000000) := by simp only [q11EdgeS005G007082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4468947137000000000 < (10383070894457867941 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G007082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G007082F01AtanShifted.lo = N3.frac (81284937543590756102523156965431230505924122089138208306372093195862362626869544971417253318636168994887935001259845306501634015578386030121287449152859571905504447636121) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3eb4fb90a1740caf
  have hBridge24 : q11EdgeS005G007082F01AtanShifted.hi = N3.frac (16256987508754529937264440706579193269236124768464778472962927920937151987532366784051804070968024307462942676157490298940350246155455189605805836835557521684828695388027) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ef7b4c4dc6d8a41
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (16256987508754529937264440706579193269236124768464778472962927920937151987532366784051804070968024307462942676157490298940350246155455189605805836835557521684828695388027 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (46572257767017217377115357003559148899083734210300213274779537157927369372560682403797061889589395808332079095755088624698509387795640989341415766839070690509954615517317 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G007082F01AtanShifted.hi) = N3.frac (46572257767017217377115357003559148899083734210300213274779537157927369372560682403797061889589395808332079095755088624698509387795640989341415766839070690509954615517317) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (81284937543590756102523156965431230505924122089138208306372093195862362626869544971417253318636168994887935001259845306501634015578386030121287449152859571905504447636121 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (232861288835267980470375790080897698967231326029334097463397623155518687732638906125134275559529678907524110309236347059894579916753903834060690464789871112617722976066919 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G007082F01AtanShifted.lo) = N3.frac (232861288835267980470375790080897698967231326029334097463397623155518687732638906125134275559529678907524110309236347059894579916753903834060690464789871112617722976066919) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G007082F01AtanPositive.lo = N3.frac (46572257767017217377115357003559148899083734210300213274779537157927369372560682403797061889589395808332079095755088624698509387795640989341415766839070690509954615517317) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e07a33bb89863a3b
  have hBridge46 : q11EdgeS005G007082F01AtanPositive.hi = N3.frac (232861288835267980470375790080897698967231326029334097463397623155518687732638906125134275559529678907524110309236347059894579916753903834060690464789871112617722976066919) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f45786f611ff7c4a
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (46572257767017217377115357003559148899083734210300213274779537157927369372560682403797061889589395808332079095755088624698509387795640989341415766839070690509954615517317 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (46572257767017217377115357003559148899083734210300213274779537157927369372560682403797061889589395808332079095755088624698509387795640989341415766839070690509954615517317 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G007082F01AtanShifted.hi) = q11EdgeS005G007082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (232861288835267980470375790080897698967231326029334097463397623155518687732638906125134275559529678907524110309236347059894579916753903834060690464789871112617722976066919 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (232861288835267980470375790080897698967231326029334097463397623155518687732638906125134275559529678907524110309236347059894579916753903834060690464789871112617722976066919 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G007082F01AtanShifted.lo) = q11EdgeS005G007082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G007082F01AtanValue_exact : atanI q11EdgeS005G007082F01AtanArgument = q11EdgeS005G007082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082F01AtanArgument q11EdgeS005G007082F01AtanMagnitude q11EdgeS005G007082F01AtanPositive q11EdgeS005G007082F01AtanValue
    q11EdgeS005G007082F01AtanMagnitude_exact q11EdgeS005G007082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F01AtanArgument = N3.frac (10383070894457867941) (4468947137000000000) := by simp only [q11EdgeS005G007082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4468947137000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4468947137000000000 ≤ (10383070894457867941 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082F01AtanPositive.lo = N3.frac (46572257767017217377115357003559148899083734210300213274779537157927369372560682403797061889589395808332079095755088624698509387795640989341415766839070690509954615517317) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e07a33bb89863a3b
  have hBridge10 : q11EdgeS005G007082F01AtanPositive.hi = N3.frac (232861288835267980470375790080897698967231326029334097463397623155518687732638906125134275559529678907524110309236347059894579916753903834060690464789871112617722976066919) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f45786f611ff7c4a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1280221608447 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (46572257767017217377115357003559148899083734210300213274779537157927369372560682403797061889589395808332079095755088624698509387795640989341415766839070690509954615517317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19660895001549355990188013461390387984792565766439713887476458253359933919031106030645472966763602416661735791477773928164569427287517796498519382730914839329442986196992 rfl
  have hInt13 : (46572257767017217377115357003559148899083734210300213274779537157927369372560682403797061889589395808332079095755088624698509387795640989341415766839070690509954615517317 : Int) * 1099511627776 < ((1280221608447 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20337444823939389272058115524503493257503072515898028474251748038928029096118786906831985070568307511414894711594584849670226395496067145473915384321885160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS005G007082F01AtanPositive.lo) = N3.frac (1280221608447) 1099511627776 := root129_rdn_cert (1280221608447 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1280221608449 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (232861288835267980470375790080897698967231326029334097463397623155518687732638906125134275559529678907524110309236347059894579916753903834060690464789871112617722976066919 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 98306887384669000356204979527257117705949847776600732639529800277587716512509925551595651803828411857265881883792335901439983472721249140134138121280801841973199995142143 rfl
  have hInt17 : (232861288835267980470375790080897698967231326029334097463397623155518687732638906125134275559529678907524110309236347059894579916753903834060690464789871112617722976066919 : Int) * 1099511627776 ≤ (1280221608449 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 101684811742774725955025665402212288505528343635087979169111231183852098563239539135791638382831137783117270631569457987733995641196675569728035713983198158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS005G007082F01AtanPositive.hi) = N3.frac (1280221608449) 1099511627776 := root129_rup_cert (1280221608449 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082F01AtanValue.lo = N3.frac (1280221608447) (1099511627776) := by simp only [q11EdgeS005G007082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082F01AtanValue.hi = N3.frac (1280221608449) (1099511627776) := by simp only [q11EdgeS005G007082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1280221608447 : Int) * 1099511627776 = (1280221608447 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082F01AtanPositive.lo) = q11EdgeS005G007082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1280221608449 : Int) * 1099511627776 = (1280221608449 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082F01AtanPositive.hi) = q11EdgeS005G007082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082F01 : EV := ⟨⟨((1649936513317 : Rat) / 1099511627776), ((1649936513323 : Rat) / 1099511627776)⟩, ⟨((2337790894495 : Rat) / 2199023255552), ((2337790894497 : Rat) / 2199023255552)⟩, ⟨((1280221608447 : Rat) / 1099511627776), ((1280221608449 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082F01AtU_exact : edge q11EdgeS005G007082F01U q11EdgeS005G007082Y = q11EdgeS005G007082F01 := by
  refine q11Edge082_exact q11EdgeS005G007082F01U q11EdgeS005G007082Y q11EdgeS005G007082F01LogArgument q11EdgeS005G007082F01AtanArgument q11EdgeS005G007082F01LogValue q11EdgeS005G007082F01AtanValue q11EdgeS005G007082F01
    q11EdgeS005G007082F01LogArgument_exact q11EdgeS005G007082F01AtanArgument_exact q11EdgeS005G007082F01LogValue_exact q11EdgeS005G007082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082F01U = N3.frac (10383070894457867941) (3904186467964045000) := by simp only [q11EdgeS005G007082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 3904186467964045000 ≤ (10383070894457867941 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082F01LogValue.lo = N3.frac (2337790894495) (1099511627776) := by simp only [q11EdgeS005G007082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082F01LogValue.hi = N3.frac (2337790894497) (1099511627776) := by simp only [q11EdgeS005G007082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2337790894495 : Int) * (2199023255552 : Int) = (2337790894495 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.lo) = N3.frac (2337790894495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2337790894497 : Int) * (2199023255552 : Int) = (2337790894497 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.hi) = N3.frac (2337790894497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082F01AtanValue.lo = N3.frac (1280221608447) (1099511627776) := by simp only [q11EdgeS005G007082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082F01AtanValue.hi = N3.frac (1280221608449) (1099511627776) := by simp only [q11EdgeS005G007082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2337790894495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (138767638943 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.lo) - (1 : Rat)) = N3.frac (138767638943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (10383070894457867941 : Int) * (138767638943 : Int) * (8585396837064358389182627840000 : Int) = (1440834233001701478162262826363 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.lo) - (1 : Rat))) = N3.frac (1440834233001701478162262826363) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (1280221608447 : Int) * (13414682557913059983097856 : Int) = (17878883411858611456996875 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082F01AtanValue.lo) = N3.frac (17878883411858611456996875) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8585396837064358389182627840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1440834233001701478162262826363 : Int) * 13414682557913059983097856 + (17878883411858611456996875 : Int) * 8585396837064358389182627840000) * (8585396837064358389182627840000 : Int) = (12883319616591212810640262826363 : Int) * 8585396837064358389182627840000 * 13414682557913059983097856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F01AtanValue.lo)) = N3.frac (12883319616591212810640262826363) (8585396837064358389182627840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2337790894497 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (138767638945 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.hi) - (1 : Rat)) = N3.frac (138767638945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1717079367412871677836525568000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (10383070894457867941 : Int) * (138767638945 : Int) * (1717079367412871677836525568000 : Int) = (288166846604493523990235712449 : Int) * 3904186467964045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.hi) - (1 : Rat))) = N3.frac (288166846604493523990235712449) (1717079367412871677836525568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (1280221608449 : Int) * (13414682557913059983097856 : Int) = (17878883411886542376603125 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082F01AtanValue.hi) = N3.frac (17878883411886542376603125) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1717079367412871677836525568000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1717079367412871677836525568000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((288166846604493523990235712449 : Int) * 13414682557913059983097856 + (17878883411886542376603125 : Int) * 1717079367412871677836525568000) * (1717079367412871677836525568000 : Int) = (2576663923325970948195435712449 : Int) * 1717079367412871677836525568000 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F01AtanValue.hi)) = N3.frac (2576663923325970948195435712449) (1717079367412871677836525568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8585396837064358389182627840000 : Nat) := by decide +kernel
  have hInt79 : (1649936513317 : Int) * 8585396837064358389182627840000 ≤ (12883319616591212810640262826363 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (12883319616591212810640262826363 : Int) * 1099511627776 < ((1649936513317 : Int)+1) * 8585396837064358389182627840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F01AtanValue.lo))) = N3.frac (1649936513317) 1099511627776 := root129_rdn_cert (1649936513317 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1717079367412871677836525568000 : Nat) := by decide +kernel
  have hInt83 : ((1649936513323 : Int)-1) * 1717079367412871677836525568000 < (2576663923325970948195435712449 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2576663923325970948195435712449 : Int) * 1099511627776 ≤ (1649936513323 : Int) * 1717079367412871677836525568000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F01AtanValue.hi))) = N3.frac (1649936513323) 1099511627776 := root129_rup_cert (1649936513323 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082F01.g.lo = N3.frac (1649936513317) (1099511627776) := by simp only [q11EdgeS005G007082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1649936513317 : Int) * 1099511627776 = (1649936513317 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F01AtanValue.lo))) = q11EdgeS005G007082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082F01.g.hi = N3.frac (1649936513323) (1099511627776) := by simp only [q11EdgeS005G007082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1649936513323 : Int) * 1099511627776 = (1649936513323 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082F01AtanValue.hi))) = q11EdgeS005G007082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082F01.l.lo = N3.frac (2337790894495) (2199023255552) := by simp only [q11EdgeS005G007082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2337790894495 : Int) * 2199023255552 = (2337790894495 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.lo) = q11EdgeS005G007082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082F01.l.hi = N3.frac (2337790894497) (2199023255552) := by simp only [q11EdgeS005G007082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2337790894497 : Int) * 2199023255552 = (2337790894497 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082F01LogValue.hi) = q11EdgeS005G007082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082F01.a.lo = N3.frac (1280221608447) (1099511627776) := by simp only [q11EdgeS005G007082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1280221608447 : Int) * 1099511627776 = (1280221608447 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082F01AtanValue.lo = q11EdgeS005G007082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082F01.a.hi = N3.frac (1280221608449) (1099511627776) := by simp only [q11EdgeS005G007082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1280221608449 : Int) * 1099511627776 = (1280221608449 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082F01AtanValue.hi = q11EdgeS005G007082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082F01_exact : edge (q11EdgeS005G007082X + frequencyEdge 1) q11EdgeS005G007082Y = q11EdgeS005G007082F01 := by
  rw [q11EdgeS005G007082F01U_exact]
  exact q11EdgeS005G007082F01AtU_exact

end Li2Lean.P0.Q11Data
end
