/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Endpoint0.Coordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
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

def q11EdgeEndpoint0082E0U : Rat := ((1504 : Rat) / 625)
def q11EdgeEndpoint0082E0LogArgument : Rat := ((2262016 : Rat) / 390625)
def q11EdgeEndpoint0082E0AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082E0U_exact : q11EdgeEndpoint0082X = q11EdgeEndpoint0082E0U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0U = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1504 : Int) * 625 = (1504 : Int) * 625 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082X = q11EdgeEndpoint0082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeEndpoint0082E0LogArgument_exact : q11EdgeEndpoint0082E0U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082E0LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082E0U = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1504 : Int) * (1504 : Int) * (390625 : Int) = (2262016 : Int) * 625 * 625 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0U * q11EdgeEndpoint0082E0U) = N3.frac (2262016) (390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0U ^ 2) = (q11EdgeEndpoint0082E0U * q11EdgeEndpoint0082E0U) := pow_two q11EdgeEndpoint0082E0U
  have hBridge8 : (q11EdgeEndpoint0082E0U ^ 2) = N3.frac (2262016) (390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpoint0082Y ^ 2) = (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) := pow_two q11EdgeEndpoint0082Y
  have hBridge16 : (q11EdgeEndpoint0082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2262016 : Int) * 1 + (0 : Int) * 390625) * (390625 : Int) = (2262016 : Int) * 390625 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082E0U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (2262016) (390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082E0LogArgument = N3.frac (2262016) (390625) := by simp only [q11EdgeEndpoint0082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2262016 : Int) * 390625 = (2262016 : Int) * 390625 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082E0U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082E0AtanArgument_exact : q11EdgeEndpoint0082E0U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082E0AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082E0U = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082E0U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082E0U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082E0AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082E0U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082E0AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082E0LogK : Int := 3
def q11EdgeEndpoint0082E0LogDown : Rat := ((198969031537 : Rat) / 274877906944)
def q11EdgeEndpoint0082E0LogUp : Rat := ((795876126149 : Rat) / 1099511627776)
def q11EdgeEndpoint0082E0LogY : Rat := ((-75908875407 : Rat) / 473846938481)
theorem q11EdgeEndpoint0082E0LogK_exact : logRed q11EdgeEndpoint0082E0LogArgument = q11EdgeEndpoint0082E0LogK := by
  have hBridge1 : q11EdgeEndpoint0082E0LogArgument = N3.frac (2262016) (390625) := by simp only [q11EdgeEndpoint0082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-120164 : Int) * 2262016 + (695841 : Int) * 390625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082E0LogArgument.num = (2262016 : Int) ∧ q11EdgeEndpoint0082E0LogArgument.den = (390625 : Nat) := N3.canonical hInt2 (-120164) (695841) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 21 ≤ 2262016 := by decide +kernel
  have hInt6 : (2262016 : Nat) < 2 ^ (21 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2262016 = 21 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 18 ≤ 390625 := by decide +kernel
  have hInt9 : (390625 : Nat) < 2 ^ (18 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 390625 = 18 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2262016 : Int) * 1 * (390625 : Int) = (282752 : Int) * 390625 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082E0LogArgument / pow2z (3 : Int)) = N3.frac (282752) (390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (390625 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (282752 : Int) * 3 ≤ (4 : Int) * 390625 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (390625 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 390625 ≤ (282752 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (21 : Int) - 18 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2262016 : Int) - (Nat.log2 390625 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082E0LogDown_exact : rdn (q11EdgeEndpoint0082E0LogArgument / pow2z q11EdgeEndpoint0082E0LogK) = q11EdgeEndpoint0082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeEndpoint0082E0LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E0LogArgument = N3.frac (2262016) (390625) := by simp only [q11EdgeEndpoint0082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2262016 : Int) * 1 * (390625 : Int) = (282752 : Int) * 390625 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0LogArgument / pow2z q11EdgeEndpoint0082E0LogK) = N3.frac (282752) (390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390625 : Nat) := by decide +kernel
  have hInt17 : (795876126148 : Int) * 390625 ≤ (282752 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (282752 : Int) * 1099511627776 < ((795876126148 : Int)+1) * 390625 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082E0LogArgument / pow2z q11EdgeEndpoint0082E0LogK)) = N3.frac (795876126148) 1099511627776 := root129_rdn_cert (795876126148 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082E0LogDown = N3.frac (198969031537) (274877906944) := by simp only [q11EdgeEndpoint0082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (795876126148 : Int) * 274877906944 = (198969031537 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082E0LogArgument / pow2z q11EdgeEndpoint0082E0LogK)) = q11EdgeEndpoint0082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082E0LogUp_exact : rup (q11EdgeEndpoint0082E0LogArgument / pow2z q11EdgeEndpoint0082E0LogK) = q11EdgeEndpoint0082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeEndpoint0082E0LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E0LogArgument = N3.frac (2262016) (390625) := by simp only [q11EdgeEndpoint0082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2262016 : Int) * 1 * (390625 : Int) = (282752 : Int) * 390625 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0LogArgument / pow2z q11EdgeEndpoint0082E0LogK) = N3.frac (282752) (390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390625 : Nat) := by decide +kernel
  have hInt17 : ((795876126149 : Int)-1) * 390625 < (282752 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (282752 : Int) * 1099511627776 ≤ (795876126149 : Int) * 390625 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082E0LogArgument / pow2z q11EdgeEndpoint0082E0LogK)) = N3.frac (795876126149) 1099511627776 := root129_rup_cert (795876126149 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082E0LogUp = N3.frac (795876126149) (1099511627776) := by simp only [q11EdgeEndpoint0082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (795876126149 : Int) * 1099511627776 = (795876126149 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082E0LogArgument / pow2z q11EdgeEndpoint0082E0LogK)) = q11EdgeEndpoint0082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082E0LogY_exact : logCoordinate q11EdgeEndpoint0082E0LogDown = q11EdgeEndpoint0082E0LogY := by
  have hBridge1 : q11EdgeEndpoint0082E0LogDown = N3.frac (198969031537) (274877906944) := by simp only [q11EdgeEndpoint0082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((198969031537 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-75908875407 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082E0LogDown - (1 : Rat)) = N3.frac (-75908875407) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((198969031537 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (473846938481 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082E0LogDown + (1 : Rat)) = N3.frac (473846938481) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-75908875407 : Int) * 274877906944 * (473846938481 : Int) = (-75908875407 : Int) * 274877906944 * (473846938481 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082E0LogDown - (1 : Rat)) / (q11EdgeEndpoint0082E0LogDown + (1 : Rat))) = N3.frac (-75908875407) (473846938481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082E0LogDown = ((q11EdgeEndpoint0082E0LogDown - (1 : Rat)) / (q11EdgeEndpoint0082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082E0LogDown = N3.frac (-75908875407) (473846938481) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-75908875407 : Int) * 473846938481 = (-75908875407 : Int) * 473846938481 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082E0LogDown = q11EdgeEndpoint0082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082E0LogH0 : Rat := ((31659246099748488992794938712092653331011820718330617032018099442863711876684876135022782910455137609930336165369270036 : Rat) / 31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055)
def q11EdgeEndpoint0082E0LogH1 : Rat := ((141979855027099578503663194997548712145372716031848513378814457159813792009807885591717658451607 : Rat) / 419361518526111767626414624405081899233429931659923976828442836559208442067433693504733094921765)
def q11EdgeEndpoint0082E0LogH2 : Rat := ((126843821735331164355020854129495746213821483014713384475399688077075616 : Rat) / 622574263501611060583929228226252704241357389435779848316657635382978455)
def q11EdgeEndpoint0082E0LogH3 : Rat := ((80836703590598613905542351779401326387015701265 : Rat) / 554555479868770175085832822609011473788238387531)
def q11EdgeEndpoint0082E0LogH4 : Rat := ((2521699548475981629201812 : Rat) / 22228561189673843260148739)
def q11EdgeEndpoint0082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082E0LogP1 : Rat := ((5762157365555449415649 : Rat) / 224530921107816598587361)
def q11EdgeEndpoint0082E0LogP2 : Rat := ((33202457505424917107842187263114815566091201 : Rat) / 50414134533524561371439347509910133980748944321)
def q11EdgeEndpoint0082E0LogP3 : Rat := ((191317785069425999186966383050861433385376213021625131734490604449 : Rat) / 11319532063665655646980531422295503713479225262468724514848320643326881)
def q11EdgeEndpoint0082E0LogP4 : Rat := ((1102403184399547409457736004248180804538610510178343914437876484971362568944877849622401 : Rat) / 2541584960764313743190391663061102419596545040363175617142077797328536012529901172755958151041)
def q11EdgeEndpoint0082E0LogP5 : Rat := ((6352220628799634412657889574627697510245940187542821745018110716887122388620829649646824267197811330750353249 : Rat) / 570664412314185274181895790192752785460202672948426192884030686657392034894490448666020950469025813567723114071592801)
def q11EdgeEndpoint0082E0LogP6 : Rat := ((36602494883871081776544387912613360434832330971795791238383524533131442219864842365175403016020498409807215892434063661857378593601 : Rat) / 128131806140354856847269366583262964562551577810520303997271100023955199294485227165078597540432569388354765756974411193616201249315817188161)
theorem q11EdgeEndpoint0082E0LogH6_exact : hsum (q11EdgeEndpoint0082E0LogY ^ 2) 6 0 = q11EdgeEndpoint0082E0LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge8 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082E0LogH5_exact : hsum (q11EdgeEndpoint0082E0LogY ^ 2) 5 1 = q11EdgeEndpoint0082E0LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge8 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5762157365555449415649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 224530921107816598587361 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH6)) = q11EdgeEndpoint0082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082E0LogY ^ 2) 5 0 q11EdgeEndpoint0082E0LogH6 q11EdgeEndpoint0082E0LogH5 q11EdgeEndpoint0082E0LogH6_exact hBridge32
theorem q11EdgeEndpoint0082E0LogH4_exact : hsum (q11EdgeEndpoint0082E0LogY ^ 2) 4 2 = q11EdgeEndpoint0082E0LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge8 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E0LogH4 = N3.frac (2521699548475981629201812) (22228561189673843260148739) := by simp only [q11EdgeEndpoint0082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2469840132185982584460971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5762157365555449415649 : Int) * (1 : Int) * (2469840132185982584460971 : Int) = (5762157365555449415649 : Int) * 224530921107816598587361 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH5) = N3.frac (5762157365555449415649) (2469840132185982584460971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2469840132185982584460971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22228561189673843260148739 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2469840132185982584460971 + (5762157365555449415649 : Int) * 9) * (22228561189673843260148739 : Int) = (2521699548475981629201812 : Int) * 9 * 2469840132185982584460971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH5)) = N3.frac (2521699548475981629201812) (22228561189673843260148739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22228561189673843260148739 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22228561189673843260148739 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2521699548475981629201812 : Int) * 22228561189673843260148739 = (2521699548475981629201812 : Int) * 22228561189673843260148739 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH5)) = q11EdgeEndpoint0082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082E0LogY ^ 2) 4 1 q11EdgeEndpoint0082E0LogH5 q11EdgeEndpoint0082E0LogH4 q11EdgeEndpoint0082E0LogH5_exact hBridge32
theorem q11EdgeEndpoint0082E0LogH3_exact : hsum (q11EdgeEndpoint0082E0LogY ^ 2) 3 3 = q11EdgeEndpoint0082E0LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge8 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E0LogH3 = N3.frac (80836703590598613905542351779401326387015701265) (554555479868770175085832822609011473788238387531) := by simp only [q11EdgeEndpoint0082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082E0LogH4 = N3.frac (2521699548475981629201812) (22228561189673843260148739) := by simp only [q11EdgeEndpoint0082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22228561189673843260148739 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (554555479868770175085832822609011473788238387531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5762157365555449415649 : Int) * (2521699548475981629201812 : Int) * (554555479868770175085832822609011473788238387531 : Int) = (1614492180774303178994805692399687274410217332 : Int) * 224530921107816598587361 * 22228561189673843260148739 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH4) = N3.frac (1614492180774303178994805692399687274410217332) (554555479868770175085832822609011473788238387531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (554555479868770175085832822609011473788238387531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (554555479868770175085832822609011473788238387531 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 554555479868770175085832822609011473788238387531 + (1614492180774303178994805692399687274410217332 : Int) * 7) * (554555479868770175085832822609011473788238387531 : Int) = (80836703590598613905542351779401326387015701265 : Int) * 7 * 554555479868770175085832822609011473788238387531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH4)) = N3.frac (80836703590598613905542351779401326387015701265) (554555479868770175085832822609011473788238387531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (554555479868770175085832822609011473788238387531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (554555479868770175085832822609011473788238387531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (80836703590598613905542351779401326387015701265 : Int) * 554555479868770175085832822609011473788238387531 = (80836703590598613905542351779401326387015701265 : Int) * 554555479868770175085832822609011473788238387531 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH4)) = q11EdgeEndpoint0082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082E0LogY ^ 2) 3 2 q11EdgeEndpoint0082E0LogH4 q11EdgeEndpoint0082E0LogH3 q11EdgeEndpoint0082E0LogH4_exact hBridge32
theorem q11EdgeEndpoint0082E0LogH2_exact : hsum (q11EdgeEndpoint0082E0LogY ^ 2) 2 4 = q11EdgeEndpoint0082E0LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge8 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E0LogH2 = N3.frac (126843821735331164355020854129495746213821483014713384475399688077075616) (622574263501611060583929228226252704241357389435779848316657635382978455) := by simp only [q11EdgeEndpoint0082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082E0LogH3 = N3.frac (80836703590598613905542351779401326387015701265) (554555479868770175085832822609011473788238387531) := by simp only [q11EdgeEndpoint0082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (554555479868770175085832822609011473788238387531 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (124514852700322212116785845645250540848271477887155969663331527076595691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5762157365555449415649 : Int) * (80836703590598613905542351779401326387015701265 : Int) * (124514852700322212116785845645250540848271477887155969663331527076595691 : Int) = (465793807001790447647001696849041073110001025511482962413632200095985 : Int) * 224530921107816598587361 * 554555479868770175085832822609011473788238387531 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH3) = N3.frac (465793807001790447647001696849041073110001025511482962413632200095985) (124514852700322212116785845645250540848271477887155969663331527076595691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (124514852700322212116785845645250540848271477887155969663331527076595691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (622574263501611060583929228226252704241357389435779848316657635382978455 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 124514852700322212116785845645250540848271477887155969663331527076595691 + (465793807001790447647001696849041073110001025511482962413632200095985 : Int) * 5) * (622574263501611060583929228226252704241357389435779848316657635382978455 : Int) = (126843821735331164355020854129495746213821483014713384475399688077075616 : Int) * 5 * 124514852700322212116785845645250540848271477887155969663331527076595691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH3)) = N3.frac (126843821735331164355020854129495746213821483014713384475399688077075616) (622574263501611060583929228226252704241357389435779848316657635382978455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (622574263501611060583929228226252704241357389435779848316657635382978455 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (622574263501611060583929228226252704241357389435779848316657635382978455 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (126843821735331164355020854129495746213821483014713384475399688077075616 : Int) * 622574263501611060583929228226252704241357389435779848316657635382978455 = (126843821735331164355020854129495746213821483014713384475399688077075616 : Int) * 622574263501611060583929228226252704241357389435779848316657635382978455 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH3)) = q11EdgeEndpoint0082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082E0LogY ^ 2) 2 3 q11EdgeEndpoint0082E0LogH3 q11EdgeEndpoint0082E0LogH2 q11EdgeEndpoint0082E0LogH3_exact hBridge32
theorem q11EdgeEndpoint0082E0LogH1_exact : hsum (q11EdgeEndpoint0082E0LogY ^ 2) 1 5 = q11EdgeEndpoint0082E0LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge8 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E0LogH1 = N3.frac (141979855027099578503663194997548712145372716031848513378814457159813792009807885591717658451607) (419361518526111767626414624405081899233429931659923976828442836559208442067433693504733094921765) := by simp only [q11EdgeEndpoint0082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082E0LogH2 = N3.frac (126843821735331164355020854129495746213821483014713384475399688077075616) (622574263501611060583929228226252704241357389435779848316657635382978455) := by simp only [q11EdgeEndpoint0082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (622574263501611060583929228226252704241357389435779848316657635382978455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (139787172842037255875471541468360633077809977219974658942814278853069480689144564501577698307255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5762157365555449415649 : Int) * (126843821735331164355020854129495746213821483014713384475399688077075616 : Int) * (139787172842037255875471541468360633077809977219974658942814278853069480689144564501577698307255 : Int) = (730894061687440876063884509729359689187579603957951478666726102248103773554440363379986714784 : Int) * 224530921107816598587361 * 622574263501611060583929228226252704241357389435779848316657635382978455 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH2) = N3.frac (730894061687440876063884509729359689187579603957951478666726102248103773554440363379986714784) (139787172842037255875471541468360633077809977219974658942814278853069480689144564501577698307255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (139787172842037255875471541468360633077809977219974658942814278853069480689144564501577698307255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (419361518526111767626414624405081899233429931659923976828442836559208442067433693504733094921765 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 139787172842037255875471541468360633077809977219974658942814278853069480689144564501577698307255 + (730894061687440876063884509729359689187579603957951478666726102248103773554440363379986714784 : Int) * 3) * (419361518526111767626414624405081899233429931659923976828442836559208442067433693504733094921765 : Int) = (141979855027099578503663194997548712145372716031848513378814457159813792009807885591717658451607 : Int) * 3 * 139787172842037255875471541468360633077809977219974658942814278853069480689144564501577698307255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH2)) = N3.frac (141979855027099578503663194997548712145372716031848513378814457159813792009807885591717658451607) (419361518526111767626414624405081899233429931659923976828442836559208442067433693504733094921765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (419361518526111767626414624405081899233429931659923976828442836559208442067433693504733094921765 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (419361518526111767626414624405081899233429931659923976828442836559208442067433693504733094921765 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (141979855027099578503663194997548712145372716031848513378814457159813792009807885591717658451607 : Int) * 419361518526111767626414624405081899233429931659923976828442836559208442067433693504733094921765 = (141979855027099578503663194997548712145372716031848513378814457159813792009807885591717658451607 : Int) * 419361518526111767626414624405081899233429931659923976828442836559208442067433693504733094921765 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH2)) = q11EdgeEndpoint0082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082E0LogY ^ 2) 1 4 q11EdgeEndpoint0082E0LogH2 q11EdgeEndpoint0082E0LogH1 q11EdgeEndpoint0082E0LogH2_exact hBridge32
theorem q11EdgeEndpoint0082E0LogH0_exact : hsum (q11EdgeEndpoint0082E0LogY ^ 2) 0 6 = q11EdgeEndpoint0082E0LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge8 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E0LogH0 = N3.frac (31659246099748488992794938712092653331011820718330617032018099442863711876684876135022782910455137609930336165369270036) (31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055) := by simp only [q11EdgeEndpoint0082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082E0LogH1 = N3.frac (141979855027099578503663194997548712145372716031848513378814457159813792009807885591717658451607) (419361518526111767626414624405081899233429931659923976828442836559208442067433693504733094921765) := by simp only [q11EdgeEndpoint0082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (419361518526111767626414624405081899233429931659923976828442836559208442067433693504733094921765 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5762157365555449415649 : Int) * (141979855027099578503663194997548712145372716031848513378814457159813792009807885591717658451607 : Int) * (31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 : Int) = (272703422468298912790670251491250130700673706167176423396411676707149957487901458391630634658717863705564891431665981 : Int) * 224530921107816598587361 * 419361518526111767626414624405081899233429931659923976828442836559208442067433693504733094921765 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH1) = N3.frac (272703422468298912790670251491250130700673706167176423396411676707149957487901458391630634658717863705564891431665981) (31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 + (272703422468298912790670251491250130700673706167176423396411676707149957487901458391630634658717863705564891431665981 : Int) * 1) * (31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 : Int) = (31659246099748488992794938712092653331011820718330617032018099442863711876684876135022782910455137609930336165369270036 : Int) * 1 * 31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH1)) = N3.frac (31659246099748488992794938712092653331011820718330617032018099442863711876684876135022782910455137609930336165369270036) (31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31659246099748488992794938712092653331011820718330617032018099442863711876684876135022782910455137609930336165369270036 : Int) * 31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 = (31659246099748488992794938712092653331011820718330617032018099442863711876684876135022782910455137609930336165369270036 : Int) * 31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082E0LogY ^ 2) * q11EdgeEndpoint0082E0LogH1)) = q11EdgeEndpoint0082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082E0LogY ^ 2) 0 5 q11EdgeEndpoint0082E0LogH1 q11EdgeEndpoint0082E0LogH0 q11EdgeEndpoint0082E0LogH1_exact hBridge32
theorem q11EdgeEndpoint0082E0LogP0_exact : (q11EdgeEndpoint0082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082E0LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082E0LogP1_exact : (q11EdgeEndpoint0082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082E0LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogP1 = N3.frac (5762157365555449415649) (224530921107816598587361) := by simp only [q11EdgeEndpoint0082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge10 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5762157365555449415649 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 1 * 224530921107816598587361 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0LogP0 * (q11EdgeEndpoint0082E0LogY ^ 2)) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5762157365555449415649 : Int) * 224530921107816598587361 = (5762157365555449415649 : Int) * 224530921107816598587361 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E0LogP0 * (q11EdgeEndpoint0082E0LogY ^ 2)) = q11EdgeEndpoint0082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E0LogY ^ 2) 0 q11EdgeEndpoint0082E0LogP0 q11EdgeEndpoint0082E0LogP1 q11EdgeEndpoint0082E0LogP0_exact hBridge19
theorem q11EdgeEndpoint0082E0LogP2_exact : (q11EdgeEndpoint0082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082E0LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogP2 = N3.frac (33202457505424917107842187263114815566091201) (50414134533524561371439347509910133980748944321) := by simp only [q11EdgeEndpoint0082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0LogP1 = N3.frac (5762157365555449415649) (224530921107816598587361) := by simp only [q11EdgeEndpoint0082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge10 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge9.trans hBridge8
  have hInt11 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (50414134533524561371439347509910133980748944321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5762157365555449415649 : Int) * (5762157365555449415649 : Int) * (50414134533524561371439347509910133980748944321 : Int) = (33202457505424917107842187263114815566091201 : Int) * 224530921107816598587361 * 224530921107816598587361 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0LogP1 * (q11EdgeEndpoint0082E0LogY ^ 2)) = N3.frac (33202457505424917107842187263114815566091201) (50414134533524561371439347509910133980748944321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50414134533524561371439347509910133980748944321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (50414134533524561371439347509910133980748944321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33202457505424917107842187263114815566091201 : Int) * 50414134533524561371439347509910133980748944321 = (33202457505424917107842187263114815566091201 : Int) * 50414134533524561371439347509910133980748944321 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E0LogP1 * (q11EdgeEndpoint0082E0LogY ^ 2)) = q11EdgeEndpoint0082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E0LogY ^ 2) 1 q11EdgeEndpoint0082E0LogP1 q11EdgeEndpoint0082E0LogP2 q11EdgeEndpoint0082E0LogP1_exact hBridge19
theorem q11EdgeEndpoint0082E0LogP3_exact : (q11EdgeEndpoint0082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082E0LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogP3 = N3.frac (191317785069425999186966383050861433385376213021625131734490604449) (11319532063665655646980531422295503713479225262468724514848320643326881) := by simp only [q11EdgeEndpoint0082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0LogP2 = N3.frac (33202457505424917107842187263114815566091201) (50414134533524561371439347509910133980748944321) := by simp only [q11EdgeEndpoint0082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge10 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge9.trans hBridge8
  have hInt11 : (50414134533524561371439347509910133980748944321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11319532063665655646980531422295503713479225262468724514848320643326881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33202457505424917107842187263114815566091201 : Int) * (5762157365555449415649 : Int) * (11319532063665655646980531422295503713479225262468724514848320643326881 : Int) = (191317785069425999186966383050861433385376213021625131734490604449 : Int) * 50414134533524561371439347509910133980748944321 * 224530921107816598587361 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0LogP2 * (q11EdgeEndpoint0082E0LogY ^ 2)) = N3.frac (191317785069425999186966383050861433385376213021625131734490604449) (11319532063665655646980531422295503713479225262468724514848320643326881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11319532063665655646980531422295503713479225262468724514848320643326881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11319532063665655646980531422295503713479225262468724514848320643326881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (191317785069425999186966383050861433385376213021625131734490604449 : Int) * 11319532063665655646980531422295503713479225262468724514848320643326881 = (191317785069425999186966383050861433385376213021625131734490604449 : Int) * 11319532063665655646980531422295503713479225262468724514848320643326881 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E0LogP2 * (q11EdgeEndpoint0082E0LogY ^ 2)) = q11EdgeEndpoint0082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E0LogY ^ 2) 2 q11EdgeEndpoint0082E0LogP2 q11EdgeEndpoint0082E0LogP3 q11EdgeEndpoint0082E0LogP2_exact hBridge19
theorem q11EdgeEndpoint0082E0LogP4_exact : (q11EdgeEndpoint0082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082E0LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogP4 = N3.frac (1102403184399547409457736004248180804538610510178343914437876484971362568944877849622401) (2541584960764313743190391663061102419596545040363175617142077797328536012529901172755958151041) := by simp only [q11EdgeEndpoint0082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0LogP3 = N3.frac (191317785069425999186966383050861433385376213021625131734490604449) (11319532063665655646980531422295503713479225262468724514848320643326881) := by simp only [q11EdgeEndpoint0082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge10 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge9.trans hBridge8
  have hInt11 : (11319532063665655646980531422295503713479225262468724514848320643326881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2541584960764313743190391663061102419596545040363175617142077797328536012529901172755958151041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (191317785069425999186966383050861433385376213021625131734490604449 : Int) * (5762157365555449415649 : Int) * (2541584960764313743190391663061102419596545040363175617142077797328536012529901172755958151041 : Int) = (1102403184399547409457736004248180804538610510178343914437876484971362568944877849622401 : Int) * 11319532063665655646980531422295503713479225262468724514848320643326881 * 224530921107816598587361 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0LogP3 * (q11EdgeEndpoint0082E0LogY ^ 2)) = N3.frac (1102403184399547409457736004248180804538610510178343914437876484971362568944877849622401) (2541584960764313743190391663061102419596545040363175617142077797328536012529901172755958151041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2541584960764313743190391663061102419596545040363175617142077797328536012529901172755958151041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2541584960764313743190391663061102419596545040363175617142077797328536012529901172755958151041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1102403184399547409457736004248180804538610510178343914437876484971362568944877849622401 : Int) * 2541584960764313743190391663061102419596545040363175617142077797328536012529901172755958151041 = (1102403184399547409457736004248180804538610510178343914437876484971362568944877849622401 : Int) * 2541584960764313743190391663061102419596545040363175617142077797328536012529901172755958151041 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E0LogP3 * (q11EdgeEndpoint0082E0LogY ^ 2)) = q11EdgeEndpoint0082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E0LogY ^ 2) 3 q11EdgeEndpoint0082E0LogP3 q11EdgeEndpoint0082E0LogP4 q11EdgeEndpoint0082E0LogP3_exact hBridge19
theorem q11EdgeEndpoint0082E0LogP5_exact : (q11EdgeEndpoint0082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082E0LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogP5 = N3.frac (6352220628799634412657889574627697510245940187542821745018110716887122388620829649646824267197811330750353249) (570664412314185274181895790192752785460202672948426192884030686657392034894490448666020950469025813567723114071592801) := by simp only [q11EdgeEndpoint0082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0LogP4 = N3.frac (1102403184399547409457736004248180804538610510178343914437876484971362568944877849622401) (2541584960764313743190391663061102419596545040363175617142077797328536012529901172755958151041) := by simp only [q11EdgeEndpoint0082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge10 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge9.trans hBridge8
  have hInt11 : (2541584960764313743190391663061102419596545040363175617142077797328536012529901172755958151041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (570664412314185274181895790192752785460202672948426192884030686657392034894490448666020950469025813567723114071592801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1102403184399547409457736004248180804538610510178343914437876484971362568944877849622401 : Int) * (5762157365555449415649 : Int) * (570664412314185274181895790192752785460202672948426192884030686657392034894490448666020950469025813567723114071592801 : Int) = (6352220628799634412657889574627697510245940187542821745018110716887122388620829649646824267197811330750353249 : Int) * 2541584960764313743190391663061102419596545040363175617142077797328536012529901172755958151041 * 224530921107816598587361 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0LogP4 * (q11EdgeEndpoint0082E0LogY ^ 2)) = N3.frac (6352220628799634412657889574627697510245940187542821745018110716887122388620829649646824267197811330750353249) (570664412314185274181895790192752785460202672948426192884030686657392034894490448666020950469025813567723114071592801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (570664412314185274181895790192752785460202672948426192884030686657392034894490448666020950469025813567723114071592801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (570664412314185274181895790192752785460202672948426192884030686657392034894490448666020950469025813567723114071592801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6352220628799634412657889574627697510245940187542821745018110716887122388620829649646824267197811330750353249 : Int) * 570664412314185274181895790192752785460202672948426192884030686657392034894490448666020950469025813567723114071592801 = (6352220628799634412657889574627697510245940187542821745018110716887122388620829649646824267197811330750353249 : Int) * 570664412314185274181895790192752785460202672948426192884030686657392034894490448666020950469025813567723114071592801 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E0LogP4 * (q11EdgeEndpoint0082E0LogY ^ 2)) = q11EdgeEndpoint0082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E0LogY ^ 2) 4 q11EdgeEndpoint0082E0LogP4 q11EdgeEndpoint0082E0LogP5 q11EdgeEndpoint0082E0LogP4_exact hBridge19
theorem q11EdgeEndpoint0082E0LogP6_exact : (q11EdgeEndpoint0082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082E0LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082E0LogP6 = N3.frac (36602494883871081776544387912613360434832330971795791238383524533131442219864842365175403016020498409807215892434063661857378593601) (128131806140354856847269366583262964562551577810520303997271100023955199294485227165078597540432569388354765756974411193616201249315817188161) := by simp only [q11EdgeEndpoint0082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0LogP5 = N3.frac (6352220628799634412657889574627697510245940187542821745018110716887122388620829649646824267197811330750353249) (570664412314185274181895790192752785460202672948426192884030686657392034894490448666020950469025813567723114071592801) := by simp only [q11EdgeEndpoint0082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge10 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge9.trans hBridge8
  have hInt11 : (570664412314185274181895790192752785460202672948426192884030686657392034894490448666020950469025813567723114071592801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (128131806140354856847269366583262964562551577810520303997271100023955199294485227165078597540432569388354765756974411193616201249315817188161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6352220628799634412657889574627697510245940187542821745018110716887122388620829649646824267197811330750353249 : Int) * (5762157365555449415649 : Int) * (128131806140354856847269366583262964562551577810520303997271100023955199294485227165078597540432569388354765756974411193616201249315817188161 : Int) = (36602494883871081776544387912613360434832330971795791238383524533131442219864842365175403016020498409807215892434063661857378593601 : Int) * 570664412314185274181895790192752785460202672948426192884030686657392034894490448666020950469025813567723114071592801 * 224530921107816598587361 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0LogP5 * (q11EdgeEndpoint0082E0LogY ^ 2)) = N3.frac (36602494883871081776544387912613360434832330971795791238383524533131442219864842365175403016020498409807215892434063661857378593601) (128131806140354856847269366583262964562551577810520303997271100023955199294485227165078597540432569388354765756974411193616201249315817188161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128131806140354856847269366583262964562551577810520303997271100023955199294485227165078597540432569388354765756974411193616201249315817188161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (128131806140354856847269366583262964562551577810520303997271100023955199294485227165078597540432569388354765756974411193616201249315817188161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36602494883871081776544387912613360434832330971795791238383524533131442219864842365175403016020498409807215892434063661857378593601 : Int) * 128131806140354856847269366583262964562551577810520303997271100023955199294485227165078597540432569388354765756974411193616201249315817188161 = (36602494883871081776544387912613360434832330971795791238383524533131442219864842365175403016020498409807215892434063661857378593601 : Int) * 128131806140354856847269366583262964562551577810520303997271100023955199294485227165078597540432569388354765756974411193616201249315817188161 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E0LogP5 * (q11EdgeEndpoint0082E0LogY ^ 2)) = q11EdgeEndpoint0082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E0LogY ^ 2) 5 q11EdgeEndpoint0082E0LogP5 q11EdgeEndpoint0082E0LogP6 q11EdgeEndpoint0082E0LogP5_exact hBridge19
def q11EdgeEndpoint0082E0LogPositive : QI := ⟨((1931032369991 : Rat) / 1099511627776), ((241379046275 : Rat) / 137438953472)⟩
theorem q11EdgeEndpoint0082E0LogPositive_exact : logPos q11EdgeEndpoint0082E0LogArgument q11EdgeEndpoint0082E0LogK = q11EdgeEndpoint0082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082E0LogArgument q11EdgeEndpoint0082E0LogK q11EdgeEndpoint0082E0LogDown q11EdgeEndpoint0082E0LogUp q11EdgeEndpoint0082E0LogY q11EdgeEndpoint0082E0LogH0 q11EdgeEndpoint0082E0LogP6 q11EdgeEndpoint0082E0LogPositive
    q11EdgeEndpoint0082E0LogDown_exact q11EdgeEndpoint0082E0LogUp_exact q11EdgeEndpoint0082E0LogY_exact q11EdgeEndpoint0082E0LogH0_exact q11EdgeEndpoint0082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E0LogDown = N3.frac (198969031537) (274877906944) := by simp only [q11EdgeEndpoint0082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082E0LogUp = N3.frac (795876126149) (1099511627776) := by simp only [q11EdgeEndpoint0082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082E0LogY = N3.frac (-75908875407) (473846938481) := by simp only [q11EdgeEndpoint0082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082E0LogH0 = N3.frac (31659246099748488992794938712092653331011820718330617032018099442863711876684876135022782910455137609930336165369270036) (31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055) := by simp only [q11EdgeEndpoint0082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082E0LogP6 = N3.frac (36602494883871081776544387912613360434832330971795791238383524533131442219864842365175403016020498409807215892434063661857378593601) (128131806140354856847269366583262964562551577810520303997271100023955199294485227165078597540432569388354765756974411193616201249315817188161) := by simp only [q11EdgeEndpoint0082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (198969031537 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (473846938481 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-75908875407 : Int) * 1 < (0 : Int) * 473846938481 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpoint0082E0LogY) = N3.frac (75908875407) (473846938481) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-75908875407) (473846938481))
  have hInt18 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-75908875407 : Int) * (31659246099748488992794938712092653331011820718330617032018099442863711876684876135022782910455137609930336165369270036 : Int) * (14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455 : Int) = (-2403217767665358744990581923396442265943819828151980049316894040377277620128818410734672137056147878495241653926642067309262404652 : Int) * 473846938481 * 31386542677280190080004268460601403200311147012163440608621687766156561919196974676631152275796419746224771273937604055 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogH0) = N3.frac (-2403217767665358744990581923396442265943819828151980049316894040377277620128818410734672137056147878495241653926642067309262404652) (14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2403217767665358744990581923396442265943819828151980049316894040377277620128818410734672137056147878495241653926642067309262404652 : Int) * (14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455 : Int) = (-4806435535330717489981163846792884531887639656303960098633788080754555240257636821469344274112295756990483307853284134618524809304 : Int) * 1 * 14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogH0)) = N3.frac (-4806435535330717489981163846792884531887639656303960098633788080754555240257636821469344274112295756990483307853284134618524809304) (14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (128131806140354856847269366583262964562551577810520303997271100023955199294485227165078597540432569388354765756974411193616201249315817188161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60714864061648145904017609160215243133317060567171099162796337324930296946394036039054308240271109617092504487448219217552653893309467370498767768523441 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (75908875407 : Int) * (36602494883871081776544387912613360434832330971795791238383524533131442219864842365175403016020498409807215892434063661857378593601 : Int) * (60714864061648145904017609160215243133317060567171099162796337324930296946394036039054308240271109617092504487448219217552653893309467370498767768523441 : Int) = (2778454223725124880426016157063644381011270754673433948161437199867002491021939819477794863244112038748097578068327652470637929865287196470607 : Int) * 473846938481 * 128131806140354856847269366583262964562551577810520303997271100023955199294485227165078597540432569388354765756974411193616201249315817188161 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpoint0082E0LogY) * q11EdgeEndpoint0082E0LogP6) = N3.frac (2778454223725124880426016157063644381011270754673433948161437199867002491021939819477794863244112038748097578068327652470637929865287196470607) (60714864061648145904017609160215243133317060567171099162796337324930296946394036039054308240271109617092504487448219217552653893309467370498767768523441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (473846938481 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-75908875407 : Int) * (-75908875407 : Int) * (224530921107816598587361 : Int) = (5762157365555449415649 : Int) * 473846938481 * 473846938481 := by decide +kernel
  have hBridge37 : (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) = N3.frac (5762157365555449415649) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpoint0082E0LogY ^ 2) = (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogY) := pow_two q11EdgeEndpoint0082E0LogY
  have hBridge39 : (q11EdgeEndpoint0082E0LogY ^ 2) = N3.frac (5762157365555449415649) (224530921107816598587361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 224530921107816598587361 - (5762157365555449415649 : Int) * 1) * (224530921107816598587361 : Int) = (218768763742261149171712 : Int) * 1 * 224530921107816598587361 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpoint0082E0LogY ^ 2)) = N3.frac (218768763742261149171712) (224530921107816598587361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (60714864061648145904017609160215243133317060567171099162796337324930296946394036039054308240271109617092504487448219217552653893309467370498767768523441 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (224530921107816598587361 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (59156733005910253468522333986279812881717818603463406219089289964667457347423626835232322075869209445327212431392464511803702248948389828055750328451072 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (218768763742261149171712 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2778454223725124880426016157063644381011270754673433948161437199867002491021939819477794863244112038748097578068327652470637929865287196470607 : Int) * 224530921107816598587361 * (59156733005910253468522333986279812881717818603463406219089289964667457347423626835232322075869209445327212431392464511803702248948389828055750328451072 : Int) = (2778454223725124880426016157063644381011270754673433948161437199867002491021939819477794863244112038748097578068327652470637929865287196470607 : Int) * 60714864061648145904017609160215243133317060567171099162796337324930296946394036039054308240271109617092504487448219217552653893309467370498767768523441 * (218768763742261149171712 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpoint0082E0LogY) * q11EdgeEndpoint0082E0LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E0LogY ^ 2))) = N3.frac (2778454223725124880426016157063644381011270754673433948161437199867002491021939819477794863244112038748097578068327652470637929865287196470607) (59156733005910253468522333986279812881717818603463406219089289964667457347423626835232322075869209445327212431392464511803702248948389828055750328451072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (59156733005910253468522333986279812881717818603463406219089289964667457347423626835232322075869209445327212431392464511803702248948389828055750328451072 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (29578366502955126734261166993139906440858909301731703109544644982333728673711813417616161037934604722663606215696232255901851124474194914027875164225536 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2778454223725124880426016157063644381011270754673433948161437199867002491021939819477794863244112038748097578068327652470637929865287196470607 : Int) * (29578366502955126734261166993139906440858909301731703109544644982333728673711813417616161037934604722663606215696232255901851124474194914027875164225536 : Int) = (2778454223725124880426016157063644381011270754673433948161437199867002491021939819477794863244112038748097578068327652470637929865287196470607 : Int) * 1 * 59156733005910253468522333986279812881717818603463406219089289964667457347423626835232322075869209445327212431392464511803702248948389828055750328451072 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpoint0082E0LogY) * q11EdgeEndpoint0082E0LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E0LogY ^ 2)))) = N3.frac (2778454223725124880426016157063644381011270754673433948161437199867002491021939819477794863244112038748097578068327652470637929865287196470607) (29578366502955126734261166993139906440858909301731703109544644982333728673711813417616161037934604722663606215696232255901851124474194914027875164225536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeEndpoint0082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeEndpoint0082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeEndpoint0082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpoint0082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((795876126149 : Int) * 274877906944 - (198969031537 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeEndpoint0082E0LogUp - q11EdgeEndpoint0082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (795876126148 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (198969031537 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (795876126148 : Int) = (1 : Int) * 1099511627776 * (198969031537 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082E0LogUp - q11EdgeEndpoint0082E0LogDown) / q11EdgeEndpoint0082E0LogDown) = N3.frac (1) (795876126148) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (29578366502955126734261166993139906440858909301731703109544644982333728673711813417616161037934604722663606215696232255901851124474194914027875164225536 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-4806435535330717489981163846792884531887639656303960098633788080754555240257636821469344274112295756990483307853284134618524809304 : Int) * 29578366502955126734261166993139906440858909301731703109544644982333728673711813417616161037934604722663606215696232255901851124474194914027875164225536 - (2778454223725124880426016157063644381011270754673433948161437199867002491021939819477794863244112038748097578068327652470637929865287196470607 : Int) * 14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455) * (1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480 : Int) = (-525748980188402094834869481330292735218642954317174312359591219726955358005843630644322210977449991935558303950726670191192733065768585099895326981487609 : Int) * 14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455 * 29578366502955126734261166993139906440858909301731703109544644982333728673711813417616161037934604722663606215696232255901851124474194914027875164225536 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082E0LogY) * q11EdgeEndpoint0082E0LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E0LogY ^ 2))))) = N3.frac (-525748980188402094834869481330292735218642954317174312359591219726955358005843630644322210977449991935558303950726670191192733065768585099895326981487609) (1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpoint0082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (155144706503155896223484438383359418320392609748386733152862117197833545403876279637230764111175847983026346384362485320530110535247871424821198848000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-525748980188402094834869481330292735218642954317174312359591219726955358005843630644322210977449991935558303950726670191192733065768585099895326981487609 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480) * (155144706503155896223484438383359418320392609748386733152862117197833545403876279637230764111175847983026346384362485320530110535247871424821198848000000000000000000000 : Int) = (272475017746142419552385542253108083990041418726882039864032719138215663756448911383265186478009905641127483063516295476162536957476168913986034973667860772354753339223 : Int) * 1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082E0LogY) * q11EdgeEndpoint0082E0LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E0LogY ^ 2))))) + ((q11EdgeEndpoint0082E0LogK : Rat) * L2.lo)) = N3.frac (272475017746142419552385542253108083990041418726882039864032719138215663756448911383265186478009905641127483063516295476162536957476168913986034973667860772354753339223) (155144706503155896223484438383359418320392609748386733152862117197833545403876279637230764111175847983026346384362485320530110535247871424821198848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (29578366502955126734261166993139906440858909301731703109544644982333728673711813417616161037934604722663606215696232255901851124474194914027875164225536 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-4806435535330717489981163846792884531887639656303960098633788080754555240257636821469344274112295756990483307853284134618524809304 : Int) * 29578366502955126734261166993139906440858909301731703109544644982333728673711813417616161037934604722663606215696232255901851124474194914027875164225536 + (2778454223725124880426016157063644381011270754673433948161437199867002491021939819477794863244112038748097578068327652470637929865287196470607 : Int) * 14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455) * (1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480 : Int) = (-525748979882772130225105744483430957941642072405934529345513485429197266020473356631908830834892556978705979688435936603676691293998412814713735369720839 : Int) * 14872417157132467265239769065468001674520112598331156800790858081132378709540196152518956480757449252769422825839807867282121140455 * 29578366502955126734261166993139906440858909301731703109544644982333728673711813417616161037934604722663606215696232255901851124474194914027875164225536 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082E0LogY) * q11EdgeEndpoint0082E0LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E0LogY ^ 2))))) = N3.frac (-525748979882772130225105744483430957941642072405934529345513485429197266020473356631908830834892556978705979688435936603676691293998412814713735369720839) (1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (795876126148 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-525748979882772130225105744483430957941642072405934529345513485429197266020473356631908830834892556978705979688435936603676691293998412814713735369720839 : Int) * 795876126148 + (1 : Int) * 1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480) * (1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480 : Int) = (-525748979880728080775430440802023106238129190801885341502183248544805434903857648433375652413372750703349163757267158732771799181201605816193273047811079 : Int) * 1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480 * 795876126148 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082E0LogY) * q11EdgeEndpoint0082E0LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E0LogY ^ 2))))) + ((q11EdgeEndpoint0082E0LogUp - q11EdgeEndpoint0082E0LogDown) / q11EdgeEndpoint0082E0LogDown)) = N3.frac (-525748979880728080775430440802023106238129190801885341502183248544805434903857648433375652413372750703349163757267158732771799181201605816193273047811079) (1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpoint0082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (155144706503155896223484438383359418320392609748386733152862117197833545403876279637230764111175847983026346384362485320530110535247871424821198848000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-525748979880728080775430440802023106238129190801885341502183248544805434903857648433375652413372750703349163757267158732771799181201605816193273047811079 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480) * (155144706503155896223484438383359418320392609748386733152862117197833545403876279637230764111175847983026346384362485320530110535247871424821198848000000000000000000000 : Int) = (272475017775484500056261224225731644408329349794268386244280759453551476717556246343538130336656268942034218175202880066851283305872170501465231461973407738985173967017 : Int) * 1626810157662531970384364184622694854247240011595243671024955474028355077054149737968888857086403259746498341863292774074601811846080720271533134032404480 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082E0LogY) * q11EdgeEndpoint0082E0LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E0LogY ^ 2))))) + ((q11EdgeEndpoint0082E0LogUp - q11EdgeEndpoint0082E0LogDown) / q11EdgeEndpoint0082E0LogDown)) + ((q11EdgeEndpoint0082E0LogK : Rat) * L2.hi)) = N3.frac (272475017775484500056261224225731644408329349794268386244280759453551476717556246343538130336656268942034218175202880066851283305872170501465231461973407738985173967017) (155144706503155896223484438383359418320392609748386733152862117197833545403876279637230764111175847983026346384362485320530110535247871424821198848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (155144706503155896223484438383359418320392609748386733152862117197833545403876279637230764111175847983026346384362485320530110535247871424821198848000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1931032369991 : Int) * 155144706503155896223484438383359418320392609748386733152862117197833545403876279637230764111175847983026346384362485320530110535247871424821198848000000000000000000000 ≤ (272475017746142419552385542253108083990041418726882039864032719138215663756448911383265186478009905641127483063516295476162536957476168913986034973667860772354753339223 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (272475017746142419552385542253108083990041418726882039864032719138215663756448911383265186478009905641127483063516295476162536957476168913986034973667860772354753339223 : Int) * 1099511627776 < ((1931032369991 : Int)+1) * 155144706503155896223484438383359418320392609748386733152862117197833545403876279637230764111175847983026346384362485320530110535247871424821198848000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082E0LogY) * q11EdgeEndpoint0082E0LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E0LogY ^ 2))))) + ((q11EdgeEndpoint0082E0LogK : Rat) * L2.lo))) = N3.frac (1931032369991) 1099511627776 := root129_rdn_cert (1931032369991 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (155144706503155896223484438383359418320392609748386733152862117197833545403876279637230764111175847983026346384362485320530110535247871424821198848000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1931032370200 : Int)-1) * 155144706503155896223484438383359418320392609748386733152862117197833545403876279637230764111175847983026346384362485320530110535247871424821198848000000000000000000000 < (272475017775484500056261224225731644408329349794268386244280759453551476717556246343538130336656268942034218175202880066851283305872170501465231461973407738985173967017 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (272475017775484500056261224225731644408329349794268386244280759453551476717556246343538130336656268942034218175202880066851283305872170501465231461973407738985173967017 : Int) * 1099511627776 ≤ (1931032370200 : Int) * 155144706503155896223484438383359418320392609748386733152862117197833545403876279637230764111175847983026346384362485320530110535247871424821198848000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082E0LogY) * q11EdgeEndpoint0082E0LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E0LogY ^ 2))))) + ((q11EdgeEndpoint0082E0LogUp - q11EdgeEndpoint0082E0LogDown) / q11EdgeEndpoint0082E0LogDown)) + ((q11EdgeEndpoint0082E0LogK : Rat) * L2.hi))) = N3.frac (1931032370200) 1099511627776 := root129_rup_cert (1931032370200 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpoint0082E0LogPositive.lo = N3.frac (1931032369991) (1099511627776) := by simp only [q11EdgeEndpoint0082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpoint0082E0LogPositive.hi = N3.frac (241379046275) (137438953472) := by simp only [q11EdgeEndpoint0082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1931032369991 : Int) * 1099511627776 = (1931032369991 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082E0LogY) * q11EdgeEndpoint0082E0LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E0LogY ^ 2))))) + ((q11EdgeEndpoint0082E0LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1931032370200 : Int) * 137438953472 = (241379046275 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082E0LogY * q11EdgeEndpoint0082E0LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082E0LogY) * q11EdgeEndpoint0082E0LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E0LogY ^ 2))))) + ((q11EdgeEndpoint0082E0LogUp - q11EdgeEndpoint0082E0LogDown) / q11EdgeEndpoint0082E0LogDown)) + ((q11EdgeEndpoint0082E0LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpoint0082E0LogValue : QI := ⟨((1931032369991 : Rat) / 1099511627776), ((241379046275 : Rat) / 137438953472)⟩
theorem q11EdgeEndpoint0082E0LogValue_exact : logI q11EdgeEndpoint0082E0LogArgument = q11EdgeEndpoint0082E0LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082E0LogArgument q11EdgeEndpoint0082E0LogK q11EdgeEndpoint0082E0LogPositive q11EdgeEndpoint0082E0LogValue q11EdgeEndpoint0082E0LogK_exact q11EdgeEndpoint0082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E0LogArgument = N3.frac (2262016) (390625) := by simp only [q11EdgeEndpoint0082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (390625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 390625 < (2262016 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082E0LogPositive.lo = N3.frac (1931032369991) (1099511627776) := by simp only [q11EdgeEndpoint0082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082E0LogPositive.hi = N3.frac (241379046275) (137438953472) := by simp only [q11EdgeEndpoint0082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082E0LogValue.lo = N3.frac (1931032369991) (1099511627776) := by simp only [q11EdgeEndpoint0082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082E0LogValue.hi = N3.frac (241379046275) (137438953472) := by simp only [q11EdgeEndpoint0082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1931032369991 : Int) * 1099511627776 = (1931032369991 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082E0LogPositive.lo = q11EdgeEndpoint0082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (241379046275 : Int) * 137438953472 = (241379046275 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082E0LogPositive.hi = q11EdgeEndpoint0082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082E0AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082E0AtanArgument = q11EdgeEndpoint0082E0AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082E0AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082E0AtanArgument = q11EdgeEndpoint0082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082E0AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082E0AtanMagnitude = q11EdgeEndpoint0082E0AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082E0AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082E0AtanMagnitude = q11EdgeEndpoint0082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082E0AtanIndex_exact : atIdx q11EdgeEndpoint0082E0AtanReduced = q11EdgeEndpoint0082E0AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (0 : Int) * 8 < (1 : Int) * 1 := by decide +kernel
  have hBridge13 : q11EdgeEndpoint0082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082E0AtanIndex]
theorem q11EdgeEndpoint0082E0AtanRatio_exact : (q11EdgeEndpoint0082E0AtanReduced - (q11EdgeEndpoint0082E0AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082E0AtanReduced * ((q11EdgeEndpoint0082E0AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082E0AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082E0AtanReduced - ((q11EdgeEndpoint0082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082E0AtanReduced * ((q11EdgeEndpoint0082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082E0AtanReduced * ((q11EdgeEndpoint0082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082E0AtanReduced - ((q11EdgeEndpoint0082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082E0AtanReduced * ((q11EdgeEndpoint0082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082E0AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082E0AtanReduced - ((q11EdgeEndpoint0082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082E0AtanReduced * ((q11EdgeEndpoint0082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082E0AtanDown_exact : rdn q11EdgeEndpoint0082E0AtanRatio = q11EdgeEndpoint0082E0AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082E0AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082E0AtanRatio) = q11EdgeEndpoint0082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082E0AtanUp_exact : rup q11EdgeEndpoint0082E0AtanRatio = q11EdgeEndpoint0082E0AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082E0AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082E0AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082E0AtanRatio) = q11EdgeEndpoint0082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082E0AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082E0AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082E0AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082E0AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E0AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082E0AtanH6_exact : hsum (-q11EdgeEndpoint0082E0AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082E0AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082E0AtanH5_exact : hsum (-q11EdgeEndpoint0082E0AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082E0AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH6)) = q11EdgeEndpoint0082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082E0AtanDown ^ 2) 5 0 q11EdgeEndpoint0082E0AtanH6 q11EdgeEndpoint0082E0AtanH5 q11EdgeEndpoint0082E0AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082E0AtanH4_exact : hsum (-q11EdgeEndpoint0082E0AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082E0AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E0AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH5)) = q11EdgeEndpoint0082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082E0AtanDown ^ 2) 4 1 q11EdgeEndpoint0082E0AtanH5 q11EdgeEndpoint0082E0AtanH4 q11EdgeEndpoint0082E0AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082E0AtanH3_exact : hsum (-q11EdgeEndpoint0082E0AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082E0AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E0AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082E0AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH4)) = q11EdgeEndpoint0082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082E0AtanDown ^ 2) 3 2 q11EdgeEndpoint0082E0AtanH4 q11EdgeEndpoint0082E0AtanH3 q11EdgeEndpoint0082E0AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082E0AtanH2_exact : hsum (-q11EdgeEndpoint0082E0AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082E0AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E0AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082E0AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH3)) = q11EdgeEndpoint0082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082E0AtanDown ^ 2) 2 3 q11EdgeEndpoint0082E0AtanH3 q11EdgeEndpoint0082E0AtanH2 q11EdgeEndpoint0082E0AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082E0AtanH1_exact : hsum (-q11EdgeEndpoint0082E0AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082E0AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E0AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082E0AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH2)) = q11EdgeEndpoint0082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082E0AtanDown ^ 2) 1 4 q11EdgeEndpoint0082E0AtanH2 q11EdgeEndpoint0082E0AtanH1 q11EdgeEndpoint0082E0AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082E0AtanH0_exact : hsum (-q11EdgeEndpoint0082E0AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082E0AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E0AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082E0AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082E0AtanDown ^ 2)) * q11EdgeEndpoint0082E0AtanH1)) = q11EdgeEndpoint0082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082E0AtanDown ^ 2) 0 5 q11EdgeEndpoint0082E0AtanH1 q11EdgeEndpoint0082E0AtanH0 q11EdgeEndpoint0082E0AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082E0AtanP0_exact : (q11EdgeEndpoint0082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082E0AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082E0AtanP1_exact : (q11EdgeEndpoint0082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082E0AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge10 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0AtanP0 * (q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E0AtanP0 * (q11EdgeEndpoint0082E0AtanDown ^ 2)) = q11EdgeEndpoint0082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E0AtanDown ^ 2) 0 q11EdgeEndpoint0082E0AtanP0 q11EdgeEndpoint0082E0AtanP1 q11EdgeEndpoint0082E0AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082E0AtanP2_exact : (q11EdgeEndpoint0082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082E0AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge10 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0AtanP1 * (q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E0AtanP1 * (q11EdgeEndpoint0082E0AtanDown ^ 2)) = q11EdgeEndpoint0082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E0AtanDown ^ 2) 1 q11EdgeEndpoint0082E0AtanP1 q11EdgeEndpoint0082E0AtanP2 q11EdgeEndpoint0082E0AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082E0AtanP3_exact : (q11EdgeEndpoint0082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082E0AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge10 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0AtanP2 * (q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E0AtanP2 * (q11EdgeEndpoint0082E0AtanDown ^ 2)) = q11EdgeEndpoint0082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E0AtanDown ^ 2) 2 q11EdgeEndpoint0082E0AtanP2 q11EdgeEndpoint0082E0AtanP3 q11EdgeEndpoint0082E0AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082E0AtanP4_exact : (q11EdgeEndpoint0082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082E0AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge10 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0AtanP3 * (q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E0AtanP3 * (q11EdgeEndpoint0082E0AtanDown ^ 2)) = q11EdgeEndpoint0082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E0AtanDown ^ 2) 3 q11EdgeEndpoint0082E0AtanP3 q11EdgeEndpoint0082E0AtanP4 q11EdgeEndpoint0082E0AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082E0AtanP5_exact : (q11EdgeEndpoint0082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082E0AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge10 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0AtanP4 * (q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E0AtanP4 * (q11EdgeEndpoint0082E0AtanDown ^ 2)) = q11EdgeEndpoint0082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E0AtanDown ^ 2) 4 q11EdgeEndpoint0082E0AtanP4 q11EdgeEndpoint0082E0AtanP5 q11EdgeEndpoint0082E0AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082E0AtanP6_exact : (q11EdgeEndpoint0082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082E0AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082E0AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E0AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanDown) := pow_two q11EdgeEndpoint0082E0AtanDown
  have hBridge10 : (q11EdgeEndpoint0082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E0AtanP5 * (q11EdgeEndpoint0082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E0AtanP5 * (q11EdgeEndpoint0082E0AtanDown ^ 2)) = q11EdgeEndpoint0082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E0AtanDown ^ 2) 5 q11EdgeEndpoint0082E0AtanP5 q11EdgeEndpoint0082E0AtanP6 q11EdgeEndpoint0082E0AtanP5_exact hBridge19
def q11EdgeEndpoint0082E0AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082E0AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082E0AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082E0AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082E0AtanSeries_exact : atser q11EdgeEndpoint0082E0AtanRatio = q11EdgeEndpoint0082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082E0AtanRatio q11EdgeEndpoint0082E0AtanDown q11EdgeEndpoint0082E0AtanUp q11EdgeEndpoint0082E0AtanH0 q11EdgeEndpoint0082E0AtanP6 q11EdgeEndpoint0082E0AtanSeries
    q11EdgeEndpoint0082E0AtanDown_exact q11EdgeEndpoint0082E0AtanUp_exact q11EdgeEndpoint0082E0AtanH0_exact q11EdgeEndpoint0082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082E0AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082E0AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082E0AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanH0) - ((q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanH0) + ((q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082E0AtanUp - q11EdgeEndpoint0082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanH0) + ((q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082E0AtanUp - q11EdgeEndpoint0082E0AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082E0AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082E0AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanH0) - ((q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanH0) + ((q11EdgeEndpoint0082E0AtanDown * q11EdgeEndpoint0082E0AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082E0AtanUp - q11EdgeEndpoint0082E0AtanDown)) = q11EdgeEndpoint0082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082E0AtanShifted_exact : atanS q11EdgeEndpoint0082E0AtanReduced = q11EdgeEndpoint0082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082E0AtanReduced q11EdgeEndpoint0082E0AtanRatio q11EdgeEndpoint0082E0AtanIndex q11EdgeEndpoint0082E0AtanSeries q11EdgeEndpoint0082E0AtanShifted
    q11EdgeEndpoint0082E0AtanIndex_exact q11EdgeEndpoint0082E0AtanRatio_exact q11EdgeEndpoint0082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E0AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082E0AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082E0AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082E0AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082E0AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082E0AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082E0AtanSeries.lo) = q11EdgeEndpoint0082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082E0AtanSeries.hi) = q11EdgeEndpoint0082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082E0AtanPositive_exact : atanP q11EdgeEndpoint0082E0AtanMagnitude = q11EdgeEndpoint0082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082E0AtanMagnitude q11EdgeEndpoint0082E0AtanReduced q11EdgeEndpoint0082E0AtanShifted q11EdgeEndpoint0082E0AtanPositive
    q11EdgeEndpoint0082E0AtanReduced_exact q11EdgeEndpoint0082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E0AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082E0AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082E0AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082E0AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082E0AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082E0AtanShifted.lo = q11EdgeEndpoint0082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082E0AtanShifted.hi = q11EdgeEndpoint0082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082E0AtanValue_exact : atanI q11EdgeEndpoint0082E0AtanArgument = q11EdgeEndpoint0082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082E0AtanArgument q11EdgeEndpoint0082E0AtanMagnitude q11EdgeEndpoint0082E0AtanPositive q11EdgeEndpoint0082E0AtanValue
    q11EdgeEndpoint0082E0AtanMagnitude_exact q11EdgeEndpoint0082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E0AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082E0AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082E0AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082E0AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082E0AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082E0AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082E0AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082E0AtanPositive.lo) = q11EdgeEndpoint0082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082E0AtanPositive.hi) = q11EdgeEndpoint0082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082E0 : EV := ⟨⟨((-322446633507 : Rat) / 1099511627776), ((-322446633255 : Rat) / 1099511627776)⟩, ⟨((1931032369991 : Rat) / 2199023255552), ((241379046275 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082E0AtU_exact : edge q11EdgeEndpoint0082E0U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082E0 := by
  refine q11Edge082_exact q11EdgeEndpoint0082E0U q11EdgeEndpoint0082Y q11EdgeEndpoint0082E0LogArgument q11EdgeEndpoint0082E0AtanArgument q11EdgeEndpoint0082E0LogValue q11EdgeEndpoint0082E0AtanValue q11EdgeEndpoint0082E0
    q11EdgeEndpoint0082E0LogArgument_exact q11EdgeEndpoint0082E0AtanArgument_exact q11EdgeEndpoint0082E0LogValue_exact q11EdgeEndpoint0082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E0U = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (625 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 625 ≤ (1504 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082E0LogValue.lo = N3.frac (1931032369991) (1099511627776) := by simp only [q11EdgeEndpoint0082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082E0LogValue.hi = N3.frac (241379046275) (137438953472) := by simp only [q11EdgeEndpoint0082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1931032369991 : Int) * (2199023255552 : Int) = (1931032369991 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.lo) = N3.frac (1931032369991) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (241379046275 : Int) * (274877906944 : Int) = (241379046275 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.hi) = N3.frac (241379046275) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082E0AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082E0AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1931032369991 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-267990885561 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.lo) - (1 : Rat)) = N3.frac (-267990885561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (42949672960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1504 : Int) * (-267990885561 : Int) * (42949672960000 : Int) = (-12595571621367 : Int) * 625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.lo) - (1 : Rat))) = N3.frac (-12595571621367) (42949672960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E0AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42949672960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (42949672960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-12595571621367 : Int) * 1 + (0 : Int) * 42949672960000) * (42949672960000 : Int) = (-12595571621367 : Int) * 42949672960000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E0AtanValue.lo)) = N3.frac (-12595571621367) (42949672960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((241379046275 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-33498860669 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.hi) - (1 : Rat)) = N3.frac (-33498860669) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5368709120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1504 : Int) * (-33498860669 : Int) * (5368709120000 : Int) = (-1574446451443 : Int) * 625 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1574446451443) (5368709120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E0AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5368709120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5368709120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1574446451443 : Int) * 1 + (0 : Int) * 5368709120000) * (5368709120000 : Int) = (-1574446451443 : Int) * 5368709120000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E0AtanValue.hi)) = N3.frac (-1574446451443) (5368709120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42949672960000 : Nat) := by decide +kernel
  have hInt79 : (-322446633507 : Int) * 42949672960000 ≤ (-12595571621367 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-12595571621367 : Int) * 1099511627776 < ((-322446633507 : Int)+1) * 42949672960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E0AtanValue.lo))) = N3.frac (-322446633507) 1099511627776 := root129_rdn_cert (-322446633507 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5368709120000 : Nat) := by decide +kernel
  have hInt83 : ((-322446633255 : Int)-1) * 5368709120000 < (-1574446451443 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1574446451443 : Int) * 1099511627776 ≤ (-322446633255 : Int) * 5368709120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E0AtanValue.hi))) = N3.frac (-322446633255) 1099511627776 := root129_rup_cert (-322446633255 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082E0.g.lo = N3.frac (-322446633507) (1099511627776) := by simp only [q11EdgeEndpoint0082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-322446633507 : Int) * 1099511627776 = (-322446633507 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E0AtanValue.lo))) = q11EdgeEndpoint0082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082E0.g.hi = N3.frac (-322446633255) (1099511627776) := by simp only [q11EdgeEndpoint0082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-322446633255 : Int) * 1099511627776 = (-322446633255 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E0AtanValue.hi))) = q11EdgeEndpoint0082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082E0.l.lo = N3.frac (1931032369991) (2199023255552) := by simp only [q11EdgeEndpoint0082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1931032369991 : Int) * 2199023255552 = (1931032369991 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.lo) = q11EdgeEndpoint0082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082E0.l.hi = N3.frac (241379046275) (274877906944) := by simp only [q11EdgeEndpoint0082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (241379046275 : Int) * 274877906944 = (241379046275 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E0LogValue.hi) = q11EdgeEndpoint0082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082E0.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082E0AtanValue.lo = q11EdgeEndpoint0082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082E0.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082E0AtanValue.hi = q11EdgeEndpoint0082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082E0_exact : edge (q11EdgeEndpoint0082X) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082E0 := by
  rw [q11EdgeEndpoint0082E0U_exact]
  exact q11EdgeEndpoint0082E0AtU_exact

end Li2Lean.P0.Q11Data
end
