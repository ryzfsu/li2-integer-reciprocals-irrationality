/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EndpointPi.Coordinates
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

def q11EdgeEndpointPi082E0U : Rat := ((-751 : Rat) / 5000)
def q11EdgeEndpointPi082E0LogArgument : Rat := ((564001 : Rat) / 25000000)
def q11EdgeEndpointPi082E0AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082E0U_exact : q11EdgeEndpointPi082X = q11EdgeEndpointPi082E0U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0U = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-751 : Int) * 5000 = (-751 : Int) * 5000 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082X = q11EdgeEndpointPi082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeEndpointPi082E0LogArgument_exact : q11EdgeEndpointPi082E0U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082E0LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082E0U = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-751 : Int) * (-751 : Int) * (25000000 : Int) = (564001 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0U * q11EdgeEndpointPi082E0U) = N3.frac (564001) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0U ^ 2) = (q11EdgeEndpointPi082E0U * q11EdgeEndpointPi082E0U) := pow_two q11EdgeEndpointPi082E0U
  have hBridge8 : (q11EdgeEndpointPi082E0U ^ 2) = N3.frac (564001) (25000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpointPi082Y ^ 2) = (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082Y) := pow_two q11EdgeEndpointPi082Y
  have hBridge16 : (q11EdgeEndpointPi082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((564001 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (564001 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082E0U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (564001) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082E0LogArgument = N3.frac (564001) (25000000) := by simp only [q11EdgeEndpointPi082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (564001 : Int) * 25000000 = (564001 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082E0U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082E0AtanArgument_exact : q11EdgeEndpointPi082E0U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082E0AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082E0U = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082E0U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082E0U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082E0AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082E0U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082E0AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082E0LogK : Int := -5
def q11EdgeEndpointPi082E0LogDown : Rat := ((396880420849 : Rat) / 549755813888)
def q11EdgeEndpointPi082E0LogUp : Rat := ((793760841699 : Rat) / 1099511627776)
def q11EdgeEndpointPi082E0LogY : Rat := ((-152875393039 : Rat) / 946636234737)
theorem q11EdgeEndpointPi082E0LogK_exact : logRed q11EdgeEndpointPi082E0LogArgument = q11EdgeEndpointPi082E0LogK := by
  have hBridge1 : q11EdgeEndpointPi082E0LogArgument = N3.frac (564001) (25000000) := by simp only [q11EdgeEndpointPi082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4563999 : Int) * 564001 + (102964 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082E0LogArgument.num = (564001 : Int) ∧ q11EdgeEndpointPi082E0LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (-4563999) (102964) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 19 ≤ 564001 := by decide +kernel
  have hInt6 : (564001 : Nat) < 2 ^ (19 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 564001 = 19 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 24 ≤ 25000000 := by decide +kernel
  have hInt9 : (25000000 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 25000000 = 24 := N3.log2 hInt8 hInt9
  have hInt11 : (-5 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 5) = 32 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 32) = N3.frac (1) (32) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-5 : Int) = ((1 : Rat) / 32) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 5 = ((1 : Rat) / 32); rw [hBridge13]
  have hBridge16 : pow2z (-5 : Int) = ((1 : Rat) / 32) := hBridge15
  have hBridge17 : pow2z (-5 : Int) = N3.frac (1) (32) := hBridge16.trans hBridge14
  have hInt18 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (564001 : Int) * 32 * (781250 : Int) = (564001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpointPi082E0LogArgument / pow2z (-5 : Int)) = N3.frac (564001) (781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (781250 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (564001 : Int) * 3 ≤ (4 : Int) * 781250 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082E0LogArgument / pow2z (-5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (781250 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 781250 ≤ (564001 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082E0LogArgument / pow2z (-5 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (19 : Int) - 24 = -5 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082E0LogArgument.den : Int) = -5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 564001 : Int) - (Nat.log2 25000000 : Int)) = -5
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeEndpointPi082E0LogArgument (-5) he hBridge43 hBridge47
theorem q11EdgeEndpointPi082E0LogDown_exact : rdn (q11EdgeEndpointPi082E0LogArgument / pow2z q11EdgeEndpointPi082E0LogK) = q11EdgeEndpointPi082E0LogDown := by
  have hInt1 : (-5 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 5) = 32 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 32) = N3.frac (1) (32) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-5 : Int) = ((1 : Rat) / 32) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 5 = ((1 : Rat) / 32); rw [hBridge3]
  have hBridge6 : pow2z (-5 : Int) = ((1 : Rat) / 32) := hBridge5
  have hBridge7 : pow2z (-5 : Int) = N3.frac (1) (32) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeEndpointPi082E0LogK = pow2z (-5 : Int) := by simp only [q11EdgeEndpointPi082E0LogK]
  have hBridge9 : pow2z q11EdgeEndpointPi082E0LogK = N3.frac (1) (32) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeEndpointPi082E0LogArgument = N3.frac (564001) (25000000) := by simp only [q11EdgeEndpointPi082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (781250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (564001 : Int) * 32 * (781250 : Int) = (564001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082E0LogArgument / pow2z q11EdgeEndpointPi082E0LogK) = N3.frac (564001) (781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (781250 : Nat) := by decide +kernel
  have hInt18 : (793760841698 : Int) * 781250 ≤ (564001 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (564001 : Int) * 1099511627776 < ((793760841698 : Int)+1) * 781250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeEndpointPi082E0LogArgument / pow2z q11EdgeEndpointPi082E0LogK)) = N3.frac (793760841698) 1099511627776 := root129_rdn_cert (793760841698 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeEndpointPi082E0LogDown = N3.frac (396880420849) (549755813888) := by simp only [q11EdgeEndpointPi082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (793760841698 : Int) * 549755813888 = (396880420849 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeEndpointPi082E0LogArgument / pow2z q11EdgeEndpointPi082E0LogK)) = q11EdgeEndpointPi082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeEndpointPi082E0LogUp_exact : rup (q11EdgeEndpointPi082E0LogArgument / pow2z q11EdgeEndpointPi082E0LogK) = q11EdgeEndpointPi082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (32 : Int) = (1 : Int) * 1 * (32 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (32 : Rat)) = N3.frac (1) (32) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-5 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-5 : Int)).toNat = 5 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 5 = 32 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 5 = 32 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-5 : Int) = ((1 : Rat) / (32 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-5 : Int) = N3.frac (1) (32) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeEndpointPi082E0LogK = pow2z (-5 : Int) := by simp only [q11EdgeEndpointPi082E0LogK]
  have hBridge16 : pow2z q11EdgeEndpointPi082E0LogK = N3.frac (1) (32) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeEndpointPi082E0LogArgument = N3.frac (564001) (25000000) := by simp only [q11EdgeEndpointPi082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (564001 : Int) * 32 * (781250 : Int) = (564001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpointPi082E0LogArgument / pow2z q11EdgeEndpointPi082E0LogK) = N3.frac (564001) (781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (781250 : Nat) := by decide +kernel
  have hInt25 : ((793760841699 : Int)-1) * 781250 < (564001 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (564001 : Int) * 1099511627776 ≤ (793760841699 : Int) * 781250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeEndpointPi082E0LogArgument / pow2z q11EdgeEndpointPi082E0LogK)) = N3.frac (793760841699) 1099511627776 := root129_rup_cert (793760841699 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeEndpointPi082E0LogUp = N3.frac (793760841699) (1099511627776) := by simp only [q11EdgeEndpointPi082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (793760841699 : Int) * 1099511627776 = (793760841699 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeEndpointPi082E0LogArgument / pow2z q11EdgeEndpointPi082E0LogK)) = q11EdgeEndpointPi082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeEndpointPi082E0LogY_exact : logCoordinate q11EdgeEndpointPi082E0LogDown = q11EdgeEndpointPi082E0LogY := by
  have hBridge1 : q11EdgeEndpointPi082E0LogDown = N3.frac (396880420849) (549755813888) := by simp only [q11EdgeEndpointPi082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((396880420849 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-152875393039 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082E0LogDown - (1 : Rat)) = N3.frac (-152875393039) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((396880420849 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (946636234737 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082E0LogDown + (1 : Rat)) = N3.frac (946636234737) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-152875393039 : Int) * 549755813888 * (946636234737 : Int) = (-152875393039 : Int) * 549755813888 * (946636234737 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082E0LogDown - (1 : Rat)) / (q11EdgeEndpointPi082E0LogDown + (1 : Rat))) = N3.frac (-152875393039) (946636234737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082E0LogDown = ((q11EdgeEndpointPi082E0LogDown - (1 : Rat)) / (q11EdgeEndpointPi082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082E0LogDown = N3.frac (-152875393039) (946636234737) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-152875393039 : Int) * 946636234737 = (-152875393039 : Int) * 946636234737 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082E0LogDown = q11EdgeEndpointPi082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082E0LogH0 : Rat := ((74815151042223125560507472033537960291033863374976960918172644916177852909786663828188972991974566382008330527546615901316 : Rat) / 74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955)
def q11EdgeEndpointPi082E0LogH1 : Rat := ((28025518867526995850552924964504968433820731206303910159713488197230054028004670313199299922526041 : Rat) / 82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195)
def q11EdgeEndpointPi082E0LogH2 : Rat := ((18821256194314876714130149119802621093071506212523716707679450497656397856 : Rat) / 92350280603754188167600497364720108905503581671650701012315718600233222155)
def q11EdgeEndpointPi082E0LogH3 : Rat := ((3005449400738542339649113798424843363432797263485 : Rat) / 20611137798584406054873500083661753154891025044399)
def q11EdgeEndpointPi082E0LogH4 : Rat := ((372876286750331436553724 : Rat) / 3285773923362496740016953)
def q11EdgeEndpointPi082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082E0LogP1 : Rat := ((23370885796828729655521 : Rat) / 896120160917044565459169)
def q11EdgeEndpointPi082E0LogP2 : Rat := ((546198302928410845886566216601371955325781441 : Rat) / 803031342801989846293772730532276096943806170561)
def q11EdgeEndpointPi082E0LogP3 : Rat := ((12765138160161552974414712144617997465361663283980437090930064985761 : Rat) / 719612576133149518189094784660156692770157779259615852044018586495323809)
def q11EdgeEndpointPi082E0LogP4 : Rat := ((298332586121876060025199002996276552131388546620119133893301717433148181259907857300036481 : Rat) / 644859337522366929722511797642985306810075162706239112997303281222833347644608507301019423054721)
def q11EdgeEndpointPi082E0LogP5 : Rat := ((6972296799726936997442838193745981001427899023854721302706683466180145216828104499044288610433184334039863061601 : Rat) / 577871453309402207602132603694293718946929150013309862481324168487189356122546824394001642128694195836029378105978186849)
def q11EdgeEndpointPi082E0LogP6 : Rat := ((162948752248012677677151590688899516772548789706620124628124140320759172379017145609589571154261848733308751543891833428718609132749121 : Rat) / 517842259728987911572155500388909367399331783398215289191260208808464302718842048161569943314590510689017362926096427335886839613973823762268481)
theorem q11EdgeEndpointPi082E0LogH6_exact : hsum (q11EdgeEndpointPi082E0LogY ^ 2) 6 0 = q11EdgeEndpointPi082E0LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge8 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082E0LogH5_exact : hsum (q11EdgeEndpointPi082E0LogY ^ 2) 5 1 = q11EdgeEndpointPi082E0LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge8 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23370885796828729655521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 896120160917044565459169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH6)) = q11EdgeEndpointPi082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082E0LogY ^ 2) 5 0 q11EdgeEndpointPi082E0LogH6 q11EdgeEndpointPi082E0LogH5 q11EdgeEndpointPi082E0LogH6_exact hBridge32
theorem q11EdgeEndpointPi082E0LogH4_exact : hsum (q11EdgeEndpointPi082E0LogY ^ 2) 4 2 = q11EdgeEndpointPi082E0LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge8 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E0LogH4 = N3.frac (372876286750331436553724) (3285773923362496740016953) := by simp only [q11EdgeEndpointPi082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9857321770087490220050859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23370885796828729655521 : Int) * (1 : Int) * (9857321770087490220050859 : Int) = (23370885796828729655521 : Int) * 896120160917044565459169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH5) = N3.frac (23370885796828729655521) (9857321770087490220050859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9857321770087490220050859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3285773923362496740016953 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9857321770087490220050859 + (23370885796828729655521 : Int) * 9) * (3285773923362496740016953 : Int) = (372876286750331436553724 : Int) * 9 * 9857321770087490220050859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH5)) = N3.frac (372876286750331436553724) (3285773923362496740016953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3285773923362496740016953 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3285773923362496740016953 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (372876286750331436553724 : Int) * 3285773923362496740016953 = (372876286750331436553724 : Int) * 3285773923362496740016953 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH5)) = q11EdgeEndpointPi082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082E0LogY ^ 2) 4 1 q11EdgeEndpointPi082E0LogH5 q11EdgeEndpointPi082E0LogH4 q11EdgeEndpointPi082E0LogH5_exact hBridge32
theorem q11EdgeEndpointPi082E0LogH3_exact : hsum (q11EdgeEndpointPi082E0LogY ^ 2) 3 3 = q11EdgeEndpointPi082E0LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge8 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E0LogH3 = N3.frac (3005449400738542339649113798424843363432797263485) (20611137798584406054873500083661753154891025044399) := by simp only [q11EdgeEndpointPi082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082E0LogH4 = N3.frac (372876286750331436553724) (3285773923362496740016953) := by simp only [q11EdgeEndpointPi082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3285773923362496740016953 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2944448256940629436410500011951679022127289292057 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23370885796828729655521 : Int) * (372876286750331436553724 : Int) * (2944448256940629436410500011951679022127289292057 : Int) = (8714449113987557605516255210452048757929710204 : Int) * 896120160917044565459169 * 3285773923362496740016953 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH4) = N3.frac (8714449113987557605516255210452048757929710204) (2944448256940629436410500011951679022127289292057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2944448256940629436410500011951679022127289292057 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20611137798584406054873500083661753154891025044399 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2944448256940629436410500011951679022127289292057 + (8714449113987557605516255210452048757929710204 : Int) * 7) * (20611137798584406054873500083661753154891025044399 : Int) = (3005449400738542339649113798424843363432797263485 : Int) * 7 * 2944448256940629436410500011951679022127289292057 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH4)) = N3.frac (3005449400738542339649113798424843363432797263485) (20611137798584406054873500083661753154891025044399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20611137798584406054873500083661753154891025044399 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20611137798584406054873500083661753154891025044399 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3005449400738542339649113798424843363432797263485 : Int) * 20611137798584406054873500083661753154891025044399 = (3005449400738542339649113798424843363432797263485 : Int) * 20611137798584406054873500083661753154891025044399 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH4)) = q11EdgeEndpointPi082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082E0LogY ^ 2) 3 2 q11EdgeEndpointPi082E0LogH4 q11EdgeEndpointPi082E0LogH3 q11EdgeEndpointPi082E0LogH4_exact hBridge32
theorem q11EdgeEndpointPi082E0LogH2_exact : hsum (q11EdgeEndpointPi082E0LogY ^ 2) 2 4 = q11EdgeEndpointPi082E0LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge8 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E0LogH2 = N3.frac (18821256194314876714130149119802621093071506212523716707679450497656397856) (92350280603754188167600497364720108905503581671650701012315718600233222155) := by simp only [q11EdgeEndpointPi082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082E0LogH3 = N3.frac (3005449400738542339649113798424843363432797263485) (20611137798584406054873500083661753154891025044399) := by simp only [q11EdgeEndpointPi082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20611137798584406054873500083661753154891025044399 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18470056120750837633520099472944021781100716334330140202463143720046644431 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23370885796828729655521 : Int) * (3005449400738542339649113798424843363432797263485 : Int) * (18470056120750837633520099472944021781100716334330140202463143720046644431 : Int) = (70240014712807816122009929371719862394157975638715301043261355521950685 : Int) * 896120160917044565459169 * 20611137798584406054873500083661753154891025044399 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH3) = N3.frac (70240014712807816122009929371719862394157975638715301043261355521950685) (18470056120750837633520099472944021781100716334330140202463143720046644431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18470056120750837633520099472944021781100716334330140202463143720046644431 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (92350280603754188167600497364720108905503581671650701012315718600233222155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18470056120750837633520099472944021781100716334330140202463143720046644431 + (70240014712807816122009929371719862394157975638715301043261355521950685 : Int) * 5) * (92350280603754188167600497364720108905503581671650701012315718600233222155 : Int) = (18821256194314876714130149119802621093071506212523716707679450497656397856 : Int) * 5 * 18470056120750837633520099472944021781100716334330140202463143720046644431 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH3)) = N3.frac (18821256194314876714130149119802621093071506212523716707679450497656397856) (92350280603754188167600497364720108905503581671650701012315718600233222155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92350280603754188167600497364720108905503581671650701012315718600233222155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (92350280603754188167600497364720108905503581671650701012315718600233222155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18821256194314876714130149119802621093071506212523716707679450497656397856 : Int) * 92350280603754188167600497364720108905503581671650701012315718600233222155 = (18821256194314876714130149119802621093071506212523716707679450497656397856 : Int) * 92350280603754188167600497364720108905503581671650701012315718600233222155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH3)) = q11EdgeEndpointPi082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082E0LogY ^ 2) 2 3 q11EdgeEndpointPi082E0LogH3 q11EdgeEndpointPi082E0LogH2 q11EdgeEndpointPi082E0LogH3_exact hBridge32
theorem q11EdgeEndpointPi082E0LogH1_exact : hsum (q11EdgeEndpointPi082E0LogY ^ 2) 1 5 = q11EdgeEndpointPi082E0LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge8 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E0LogH1 = N3.frac (28025518867526995850552924964504968433820731206303910159713488197230054028004670313199299922526041) (82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195) := by simp only [q11EdgeEndpointPi082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082E0LogH2 = N3.frac (18821256194314876714130149119802621093071506212523716707679450497656397856) (92350280603754188167600497364720108905503581671650701012315718600233222155) := by simp only [q11EdgeEndpointPi082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (92350280603754188167600497364720108905503581671650701012315718600233222155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23370885796828729655521 : Int) * (18821256194314876714130149119802621093071506212523716707679450497656397856 : Int) * (82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 : Int) = (439869429070188301312142509777263642500849246092570325939958944919960823207528611989024602962976 : Int) * 896120160917044565459169 * 92350280603754188167600497364720108905503581671650701012315718600233222155 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH2) = N3.frac (439869429070188301312142509777263642500849246092570325939958944919960823207528611989024602962976) (82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 + (439869429070188301312142509777263642500849246092570325939958944919960823207528611989024602962976 : Int) * 3) * (82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 : Int) = (28025518867526995850552924964504968433820731206303910159713488197230054028004670313199299922526041 : Int) * 3 * 82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH2)) = N3.frac (28025518867526995850552924964504968433820731206303910159713488197230054028004670313199299922526041) (82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28025518867526995850552924964504968433820731206303910159713488197230054028004670313199299922526041 : Int) * 82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 = (28025518867526995850552924964504968433820731206303910159713488197230054028004670313199299922526041 : Int) * 82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH2)) = q11EdgeEndpointPi082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082E0LogY ^ 2) 1 4 q11EdgeEndpointPi082E0LogH2 q11EdgeEndpointPi082E0LogH1 q11EdgeEndpointPi082E0LogH2_exact hBridge32
theorem q11EdgeEndpointPi082E0LogH0_exact : hsum (q11EdgeEndpointPi082E0LogY ^ 2) 0 6 = q11EdgeEndpointPi082E0LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge8 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E0LogH0 = N3.frac (74815151042223125560507472033537960291033863374976960918172644916177852909786663828188972991974566382008330527546615901316) (74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955) := by simp only [q11EdgeEndpointPi082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082E0LogH1 = N3.frac (28025518867526995850552924964504968433820731206303910159713488197230054028004670313199299922526041) (82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195) := by simp only [q11EdgeEndpointPi082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23370885796828729655521 : Int) * (28025518867526995850552924964504968433820731206303910159713488197230054028004670313199299922526041 : Int) * (74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 : Int) = (654981200849842251567121226103599692844622456602195233069376626988552207393154697625428918792144583051227003946081922361 : Int) * 896120160917044565459169 * 82756948315370422647722347364183114373959645880634019501320587756930279614391425103630825958689195 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH1) = N3.frac (654981200849842251567121226103599692844622456602195233069376626988552207393154697625428918792144583051227003946081922361) (74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 + (654981200849842251567121226103599692844622456602195233069376626988552207393154697625428918792144583051227003946081922361 : Int) * 1) * (74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 : Int) = (74815151042223125560507472033537960291033863374976960918172644916177852909786663828188972991974566382008330527546615901316 : Int) * 1 * 74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH1)) = N3.frac (74815151042223125560507472033537960291033863374976960918172644916177852909786663828188972991974566382008330527546615901316) (74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (74815151042223125560507472033537960291033863374976960918172644916177852909786663828188972991974566382008330527546615901316 : Int) * 74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 = (74815151042223125560507472033537960291033863374976960918172644916177852909786663828188972991974566382008330527546615901316 : Int) * 74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082E0LogY ^ 2) * q11EdgeEndpointPi082E0LogH1)) = q11EdgeEndpointPi082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082E0LogY ^ 2) 0 5 q11EdgeEndpointPi082E0LogH1 q11EdgeEndpointPi082E0LogH0 q11EdgeEndpointPi082E0LogH1_exact hBridge32
theorem q11EdgeEndpointPi082E0LogP0_exact : (q11EdgeEndpointPi082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082E0LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082E0LogP1_exact : (q11EdgeEndpointPi082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082E0LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogP1 = N3.frac (23370885796828729655521) (896120160917044565459169) := by simp only [q11EdgeEndpointPi082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge10 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (23370885796828729655521 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 1 * 896120160917044565459169 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E0LogP0 * (q11EdgeEndpointPi082E0LogY ^ 2)) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23370885796828729655521 : Int) * 896120160917044565459169 = (23370885796828729655521 : Int) * 896120160917044565459169 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E0LogP0 * (q11EdgeEndpointPi082E0LogY ^ 2)) = q11EdgeEndpointPi082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E0LogY ^ 2) 0 q11EdgeEndpointPi082E0LogP0 q11EdgeEndpointPi082E0LogP1 q11EdgeEndpointPi082E0LogP0_exact hBridge19
theorem q11EdgeEndpointPi082E0LogP2_exact : (q11EdgeEndpointPi082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082E0LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogP2 = N3.frac (546198302928410845886566216601371955325781441) (803031342801989846293772730532276096943806170561) := by simp only [q11EdgeEndpointPi082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0LogP1 = N3.frac (23370885796828729655521) (896120160917044565459169) := by simp only [q11EdgeEndpointPi082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge10 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge9.trans hBridge8
  have hInt11 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (803031342801989846293772730532276096943806170561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23370885796828729655521 : Int) * (23370885796828729655521 : Int) * (803031342801989846293772730532276096943806170561 : Int) = (546198302928410845886566216601371955325781441 : Int) * 896120160917044565459169 * 896120160917044565459169 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E0LogP1 * (q11EdgeEndpointPi082E0LogY ^ 2)) = N3.frac (546198302928410845886566216601371955325781441) (803031342801989846293772730532276096943806170561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (803031342801989846293772730532276096943806170561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (803031342801989846293772730532276096943806170561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (546198302928410845886566216601371955325781441 : Int) * 803031342801989846293772730532276096943806170561 = (546198302928410845886566216601371955325781441 : Int) * 803031342801989846293772730532276096943806170561 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E0LogP1 * (q11EdgeEndpointPi082E0LogY ^ 2)) = q11EdgeEndpointPi082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E0LogY ^ 2) 1 q11EdgeEndpointPi082E0LogP1 q11EdgeEndpointPi082E0LogP2 q11EdgeEndpointPi082E0LogP1_exact hBridge19
theorem q11EdgeEndpointPi082E0LogP3_exact : (q11EdgeEndpointPi082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082E0LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogP3 = N3.frac (12765138160161552974414712144617997465361663283980437090930064985761) (719612576133149518189094784660156692770157779259615852044018586495323809) := by simp only [q11EdgeEndpointPi082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0LogP2 = N3.frac (546198302928410845886566216601371955325781441) (803031342801989846293772730532276096943806170561) := by simp only [q11EdgeEndpointPi082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge10 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge9.trans hBridge8
  have hInt11 : (803031342801989846293772730532276096943806170561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (719612576133149518189094784660156692770157779259615852044018586495323809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (546198302928410845886566216601371955325781441 : Int) * (23370885796828729655521 : Int) * (719612576133149518189094784660156692770157779259615852044018586495323809 : Int) = (12765138160161552974414712144617997465361663283980437090930064985761 : Int) * 803031342801989846293772730532276096943806170561 * 896120160917044565459169 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E0LogP2 * (q11EdgeEndpointPi082E0LogY ^ 2)) = N3.frac (12765138160161552974414712144617997465361663283980437090930064985761) (719612576133149518189094784660156692770157779259615852044018586495323809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (719612576133149518189094784660156692770157779259615852044018586495323809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (719612576133149518189094784660156692770157779259615852044018586495323809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12765138160161552974414712144617997465361663283980437090930064985761 : Int) * 719612576133149518189094784660156692770157779259615852044018586495323809 = (12765138160161552974414712144617997465361663283980437090930064985761 : Int) * 719612576133149518189094784660156692770157779259615852044018586495323809 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E0LogP2 * (q11EdgeEndpointPi082E0LogY ^ 2)) = q11EdgeEndpointPi082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E0LogY ^ 2) 2 q11EdgeEndpointPi082E0LogP2 q11EdgeEndpointPi082E0LogP3 q11EdgeEndpointPi082E0LogP2_exact hBridge19
theorem q11EdgeEndpointPi082E0LogP4_exact : (q11EdgeEndpointPi082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082E0LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogP4 = N3.frac (298332586121876060025199002996276552131388546620119133893301717433148181259907857300036481) (644859337522366929722511797642985306810075162706239112997303281222833347644608507301019423054721) := by simp only [q11EdgeEndpointPi082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0LogP3 = N3.frac (12765138160161552974414712144617997465361663283980437090930064985761) (719612576133149518189094784660156692770157779259615852044018586495323809) := by simp only [q11EdgeEndpointPi082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge10 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge9.trans hBridge8
  have hInt11 : (719612576133149518189094784660156692770157779259615852044018586495323809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (644859337522366929722511797642985306810075162706239112997303281222833347644608507301019423054721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12765138160161552974414712144617997465361663283980437090930064985761 : Int) * (23370885796828729655521 : Int) * (644859337522366929722511797642985306810075162706239112997303281222833347644608507301019423054721 : Int) = (298332586121876060025199002996276552131388546620119133893301717433148181259907857300036481 : Int) * 719612576133149518189094784660156692770157779259615852044018586495323809 * 896120160917044565459169 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E0LogP3 * (q11EdgeEndpointPi082E0LogY ^ 2)) = N3.frac (298332586121876060025199002996276552131388546620119133893301717433148181259907857300036481) (644859337522366929722511797642985306810075162706239112997303281222833347644608507301019423054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (644859337522366929722511797642985306810075162706239112997303281222833347644608507301019423054721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (644859337522366929722511797642985306810075162706239112997303281222833347644608507301019423054721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (298332586121876060025199002996276552131388546620119133893301717433148181259907857300036481 : Int) * 644859337522366929722511797642985306810075162706239112997303281222833347644608507301019423054721 = (298332586121876060025199002996276552131388546620119133893301717433148181259907857300036481 : Int) * 644859337522366929722511797642985306810075162706239112997303281222833347644608507301019423054721 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E0LogP3 * (q11EdgeEndpointPi082E0LogY ^ 2)) = q11EdgeEndpointPi082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E0LogY ^ 2) 3 q11EdgeEndpointPi082E0LogP3 q11EdgeEndpointPi082E0LogP4 q11EdgeEndpointPi082E0LogP3_exact hBridge19
theorem q11EdgeEndpointPi082E0LogP5_exact : (q11EdgeEndpointPi082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082E0LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogP5 = N3.frac (6972296799726936997442838193745981001427899023854721302706683466180145216828104499044288610433184334039863061601) (577871453309402207602132603694293718946929150013309862481324168487189356122546824394001642128694195836029378105978186849) := by simp only [q11EdgeEndpointPi082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0LogP4 = N3.frac (298332586121876060025199002996276552131388546620119133893301717433148181259907857300036481) (644859337522366929722511797642985306810075162706239112997303281222833347644608507301019423054721) := by simp only [q11EdgeEndpointPi082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge10 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge9.trans hBridge8
  have hInt11 : (644859337522366929722511797642985306810075162706239112997303281222833347644608507301019423054721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (577871453309402207602132603694293718946929150013309862481324168487189356122546824394001642128694195836029378105978186849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (298332586121876060025199002996276552131388546620119133893301717433148181259907857300036481 : Int) * (23370885796828729655521 : Int) * (577871453309402207602132603694293718946929150013309862481324168487189356122546824394001642128694195836029378105978186849 : Int) = (6972296799726936997442838193745981001427899023854721302706683466180145216828104499044288610433184334039863061601 : Int) * 644859337522366929722511797642985306810075162706239112997303281222833347644608507301019423054721 * 896120160917044565459169 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E0LogP4 * (q11EdgeEndpointPi082E0LogY ^ 2)) = N3.frac (6972296799726936997442838193745981001427899023854721302706683466180145216828104499044288610433184334039863061601) (577871453309402207602132603694293718946929150013309862481324168487189356122546824394001642128694195836029378105978186849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577871453309402207602132603694293718946929150013309862481324168487189356122546824394001642128694195836029378105978186849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (577871453309402207602132603694293718946929150013309862481324168487189356122546824394001642128694195836029378105978186849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6972296799726936997442838193745981001427899023854721302706683466180145216828104499044288610433184334039863061601 : Int) * 577871453309402207602132603694293718946929150013309862481324168487189356122546824394001642128694195836029378105978186849 = (6972296799726936997442838193745981001427899023854721302706683466180145216828104499044288610433184334039863061601 : Int) * 577871453309402207602132603694293718946929150013309862481324168487189356122546824394001642128694195836029378105978186849 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E0LogP4 * (q11EdgeEndpointPi082E0LogY ^ 2)) = q11EdgeEndpointPi082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E0LogY ^ 2) 4 q11EdgeEndpointPi082E0LogP4 q11EdgeEndpointPi082E0LogP5 q11EdgeEndpointPi082E0LogP4_exact hBridge19
theorem q11EdgeEndpointPi082E0LogP6_exact : (q11EdgeEndpointPi082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082E0LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082E0LogP6 = N3.frac (162948752248012677677151590688899516772548789706620124628124140320759172379017145609589571154261848733308751543891833428718609132749121) (517842259728987911572155500388909367399331783398215289191260208808464302718842048161569943314590510689017362926096427335886839613973823762268481) := by simp only [q11EdgeEndpointPi082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0LogP5 = N3.frac (6972296799726936997442838193745981001427899023854721302706683466180145216828104499044288610433184334039863061601) (577871453309402207602132603694293718946929150013309862481324168487189356122546824394001642128694195836029378105978186849) := by simp only [q11EdgeEndpointPi082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge10 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge9.trans hBridge8
  have hInt11 : (577871453309402207602132603694293718946929150013309862481324168487189356122546824394001642128694195836029378105978186849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (517842259728987911572155500388909367399331783398215289191260208808464302718842048161569943314590510689017362926096427335886839613973823762268481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6972296799726936997442838193745981001427899023854721302706683466180145216828104499044288610433184334039863061601 : Int) * (23370885796828729655521 : Int) * (517842259728987911572155500388909367399331783398215289191260208808464302718842048161569943314590510689017362926096427335886839613973823762268481 : Int) = (162948752248012677677151590688899516772548789706620124628124140320759172379017145609589571154261848733308751543891833428718609132749121 : Int) * 577871453309402207602132603694293718946929150013309862481324168487189356122546824394001642128694195836029378105978186849 * 896120160917044565459169 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E0LogP5 * (q11EdgeEndpointPi082E0LogY ^ 2)) = N3.frac (162948752248012677677151590688899516772548789706620124628124140320759172379017145609589571154261848733308751543891833428718609132749121) (517842259728987911572155500388909367399331783398215289191260208808464302718842048161569943314590510689017362926096427335886839613973823762268481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517842259728987911572155500388909367399331783398215289191260208808464302718842048161569943314590510689017362926096427335886839613973823762268481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (517842259728987911572155500388909367399331783398215289191260208808464302718842048161569943314590510689017362926096427335886839613973823762268481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (162948752248012677677151590688899516772548789706620124628124140320759172379017145609589571154261848733308751543891833428718609132749121 : Int) * 517842259728987911572155500388909367399331783398215289191260208808464302718842048161569943314590510689017362926096427335886839613973823762268481 = (162948752248012677677151590688899516772548789706620124628124140320759172379017145609589571154261848733308751543891833428718609132749121 : Int) * 517842259728987911572155500388909367399331783398215289191260208808464302718842048161569943314590510689017362926096427335886839613973823762268481 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E0LogP5 * (q11EdgeEndpointPi082E0LogY ^ 2)) = q11EdgeEndpointPi082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E0LogY ^ 2) 5 q11EdgeEndpointPi082E0LogP5 q11EdgeEndpointPi082E0LogP6 q11EdgeEndpointPi082E0LogP5_exact hBridge19
def q11EdgeEndpointPi082E0LogPositive : QI := ⟨((-1042220221847 : Rat) / 274877906944), ((-4168880887157 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082E0LogPositive_exact : logPos q11EdgeEndpointPi082E0LogArgument q11EdgeEndpointPi082E0LogK = q11EdgeEndpointPi082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082E0LogArgument q11EdgeEndpointPi082E0LogK q11EdgeEndpointPi082E0LogDown q11EdgeEndpointPi082E0LogUp q11EdgeEndpointPi082E0LogY q11EdgeEndpointPi082E0LogH0 q11EdgeEndpointPi082E0LogP6 q11EdgeEndpointPi082E0LogPositive
    q11EdgeEndpointPi082E0LogDown_exact q11EdgeEndpointPi082E0LogUp_exact q11EdgeEndpointPi082E0LogY_exact q11EdgeEndpointPi082E0LogH0_exact q11EdgeEndpointPi082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E0LogDown = N3.frac (396880420849) (549755813888) := by simp only [q11EdgeEndpointPi082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082E0LogUp = N3.frac (793760841699) (1099511627776) := by simp only [q11EdgeEndpointPi082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082E0LogY = N3.frac (-152875393039) (946636234737) := by simp only [q11EdgeEndpointPi082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082E0LogH0 = N3.frac (74815151042223125560507472033537960291033863374976960918172644916177852909786663828188972991974566382008330527546615901316) (74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955) := by simp only [q11EdgeEndpointPi082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082E0LogP6 = N3.frac (162948752248012677677151590688899516772548789706620124628124140320759172379017145609589571154261848733308751543891833428718609132749121) (517842259728987911572155500388909367399331783398215289191260208808464302718842048161569943314590510689017362926096427335886839613973823762268481) := by simp only [q11EdgeEndpointPi082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (396880420849 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (946636234737 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-152875393039 : Int) * 1 < (0 : Int) * 946636234737 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpointPi082E0LogY) = N3.frac (152875393039) (946636234737) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-152875393039) (946636234737))
  have hInt18 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-152875393039 : Int) * (74815151042223125560507472033537960291033863374976960918172644916177852909786663828188972991974566382008330527546615901316 : Int) * (70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835 : Int) = (-11437395620852010804397626963423416269218176691108229937935385409218874473210766042374953613713867628341119747570911122308050737339324 : Int) * 946636234737 * 74160169841373283308940350807434360598189240918374765685103268289189300702393509130563544073182421798957103523600533978955 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogH0) = N3.frac (-11437395620852010804397626963423416269218176691108229937935385409218874473210766042374953613713867628341119747570911122308050737339324) (70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-11437395620852010804397626963423416269218176691108229937935385409218874473210766042374953613713867628341119747570911122308050737339324 : Int) * (70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835 : Int) = (-22874791241704021608795253926846832538436353382216459875870770818437748946421532084749907227427735256682239495141822244616101474678648 : Int) * 1 * 70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogH0)) = N3.frac (-22874791241704021608795253926846832538436353382216459875870770818437748946421532084749907227427735256682239495141822244616101474678648) (70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (517842259728987911572155500388909367399331783398215289191260208808464302718842048161569943314590510689017362926096427335886839613973823762268481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (490208246937548722662454392979221302708852017325897768045720137914457048741038788416301784161994486513641347978776938770631637848882795096392254263532424497 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (152875393039 : Int) * (162948752248012677677151590688899516772548789706620124628124140320759172379017145609589571154261848733308751543891833428718609132749121 : Int) * (490208246937548722662454392979221302708852017325897768045720137914457048741038788416301784161994486513641347978776938770631637848882795096392254263532424497 : Int) = (24910854545129572906549370976549566400980568992203309052791641664820046008306598811585898937683237025027339683210862095117676361302436799456768719 : Int) * 946636234737 * 517842259728987911572155500388909367399331783398215289191260208808464302718842048161569943314590510689017362926096427335886839613973823762268481 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpointPi082E0LogY) * q11EdgeEndpointPi082E0LogP6) = N3.frac (24910854545129572906549370976549566400980568992203309052791641664820046008306598811585898937683237025027339683210862095117676361302436799456768719) (490208246937548722662454392979221302708852017325897768045720137914457048741038788416301784161994486513641347978776938770631637848882795096392254263532424497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (946636234737 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-152875393039 : Int) * (-152875393039 : Int) * (896120160917044565459169 : Int) = (23370885796828729655521 : Int) * 946636234737 * 946636234737 := by decide +kernel
  have hBridge37 : (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) = N3.frac (23370885796828729655521) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpointPi082E0LogY ^ 2) = (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogY) := pow_two q11EdgeEndpointPi082E0LogY
  have hBridge39 : (q11EdgeEndpointPi082E0LogY ^ 2) = N3.frac (23370885796828729655521) (896120160917044565459169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 896120160917044565459169 - (23370885796828729655521 : Int) * 1) * (896120160917044565459169 : Int) = (872749275120215835803648 : Int) * 1 * 896120160917044565459169 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpointPi082E0LogY ^ 2)) = N3.frac (872749275120215835803648) (896120160917044565459169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (490208246937548722662454392979221302708852017325897768045720137914457048741038788416301784161994486513641347978776938770631637848882795096392254263532424497 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (896120160917044565459169 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (477423576470903986670213002661136673609995060586769969717989892045564806740569407902327013894790631744056488430627287727483354164017459386571980038968705024 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (872749275120215835803648 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (24910854545129572906549370976549566400980568992203309052791641664820046008306598811585898937683237025027339683210862095117676361302436799456768719 : Int) * 896120160917044565459169 * (477423576470903986670213002661136673609995060586769969717989892045564806740569407902327013894790631744056488430627287727483354164017459386571980038968705024 : Int) = (24910854545129572906549370976549566400980568992203309052791641664820046008306598811585898937683237025027339683210862095117676361302436799456768719 : Int) * 490208246937548722662454392979221302708852017325897768045720137914457048741038788416301784161994486513641347978776938770631637848882795096392254263532424497 * (872749275120215835803648 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpointPi082E0LogY) * q11EdgeEndpointPi082E0LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E0LogY ^ 2))) = N3.frac (24910854545129572906549370976549566400980568992203309052791641664820046008306598811585898937683237025027339683210862095117676361302436799456768719) (477423576470903986670213002661136673609995060586769969717989892045564806740569407902327013894790631744056488430627287727483354164017459386571980038968705024) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (477423576470903986670213002661136673609995060586769969717989892045564806740569407902327013894790631744056488430627287727483354164017459386571980038968705024 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (238711788235451993335106501330568336804997530293384984858994946022782403370284703951163506947395315872028244215313643863741677082008729693285990019484352512 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (24910854545129572906549370976549566400980568992203309052791641664820046008306598811585898937683237025027339683210862095117676361302436799456768719 : Int) * (238711788235451993335106501330568336804997530293384984858994946022782403370284703951163506947395315872028244215313643863741677082008729693285990019484352512 : Int) = (24910854545129572906549370976549566400980568992203309052791641664820046008306598811585898937683237025027339683210862095117676361302436799456768719 : Int) * 1 * 477423576470903986670213002661136673609995060586769969717989892045564806740569407902327013894790631744056488430627287727483354164017459386571980038968705024 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpointPi082E0LogY) * q11EdgeEndpointPi082E0LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E0LogY ^ 2)))) = N3.frac (24910854545129572906549370976549566400980568992203309052791641664820046008306598811585898937683237025027339683210862095117676361302436799456768719) (238711788235451993335106501330568336804997530293384984858994946022782403370284703951163506947395315872028244215313643863741677082008729693285990019484352512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-5 : Rat) = N3.frac (-5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-5 : Int)
  have hBridge61 : (q11EdgeEndpointPi082E0LogK : Rat) = (-5 : Rat) := by simp only [q11EdgeEndpointPi082E0LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeEndpointPi082E0LogK : Rat) = N3.frac (-5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-5 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeEndpointPi082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((793760841699 : Int) * 549755813888 - (396880420849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeEndpointPi082E0LogUp - q11EdgeEndpointPi082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (793760841698 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (396880420849 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (793760841698 : Int) = (1 : Int) * 1099511627776 * (396880420849 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082E0LogUp - q11EdgeEndpointPi082E0LogDown) / q11EdgeEndpointPi082E0LogDown) = N3.frac (1) (793760841698) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (238711788235451993335106501330568336804997530293384984858994946022782403370284703951163506947395315872028244215313643863741677082008729693285990019484352512 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-22874791241704021608795253926846832538436353382216459875870770818437748946421532084749907227427735256682239495141822244616101474678648 : Int) * 238711788235451993335106501330568336804997530293384984858994946022782403370284703951163506947395315872028244215313643863741677082008729693285990019484352512 - (24910854545129572906549370976549566400980568992203309052791641664820046008306598811585898937683237025027339683210862095117676361302436799456768719 : Int) * 70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835) * (8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920 : Int) = (-2722357838334168105208963347247699959636245664919198870424433492727161545265609780722323898754973054708579245554624714408952385924853439433494253060117738061 : Int) * 70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835 * 238711788235451993335106501330568336804997530293384984858994946022782403370284703951163506947395315872028244215313643863741677082008729693285990019484352512 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082E0LogY) * q11EdgeEndpointPi082E0LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E0LogY ^ 2))))) = N3.frac (-2722357838334168105208963347247699959636245664919198870424433492727161545265609780722323898754973054708579245554624714408952385924853439433494253060117738061) (8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpointPi082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (159357311024490733465742636615178905261514922337884416009232008186290438040923397794546561110665055380267878485412169174784826238065825257587616933478400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-2722357838334168105208963347247699959636245664919198870424433492727161545265609780722323898754973054708579245554624714408952385924853439433494253060117738061 : Int) * 100000000000000000000 + (-346573590279972654709 : Int) * 8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920) * (159357311024490733465742636615178905261514922337884416009232008186290438040923397794546561110665055380267878485412169174784826238065825257587616933478400000000000000000000 : Int) = (-604215209200930892717448906509558399728712642280585497181153124168848764141725286933087413755173045345815342853280857030272244430755724176252954051299005955478378502363481 : Int) * 8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920 * 100000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082E0LogY) * q11EdgeEndpointPi082E0LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E0LogY ^ 2))))) + ((q11EdgeEndpointPi082E0LogK : Rat) * L2.hi)) = N3.frac (-604215209200930892717448906509558399728712642280585497181153124168848764141725286933087413755173045345815342853280857030272244430755724176252954051299005955478378502363481) (159357311024490733465742636615178905261514922337884416009232008186290438040923397794546561110665055380267878485412169174784826238065825257587616933478400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (238711788235451993335106501330568336804997530293384984858994946022782403370284703951163506947395315872028244215313643863741677082008729693285990019484352512 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-22874791241704021608795253926846832538436353382216459875870770818437748946421532084749907227427735256682239495141822244616101474678648 : Int) * 238711788235451993335106501330568336804997530293384984858994946022782403370284703951163506947395315872028244215313643863741677082008729693285990019484352512 + (24910854545129572906549370976549566400980568992203309052791641664820046008306598811585898937683237025027339683210862095117676361302436799456768719 : Int) * 70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835) * (8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920 : Int) = (-2722357836590408287049893243789243991277776016850559040970201859031746628728206560140861981943960129070752653802710936584192039266616094142323677098143927731 : Int) * 70202703946094027472882462017677560863946974003154460145620790104290891259139860887065303888355760148699702472960724903120589997959835 * 238711788235451993335106501330568336804997530293384984858994946022782403370284703951163506947395315872028244215313643863741677082008729693285990019484352512 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082E0LogY) * q11EdgeEndpointPi082E0LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E0LogY ^ 2))))) = N3.frac (-2722357836590408287049893243789243991277776016850559040970201859031746628728206560140861981943960129070752653802710936584192039266616094142323677098143927731) (8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (793760841698 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2722357836590408287049893243789243991277776016850559040970201859031746628728206560140861981943960129070752653802710936584192039266616094142323677098143927731 : Int) * 793760841698 + (1 : Int) * 8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920) * (8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920 : Int) = (-2722357836579882556692159635238717537707987951182473452298607597836273987874716181415787434851016942582311997800899667264757683912386949622685724002700512691 : Int) * 8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920 * 793760841698 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082E0LogY) * q11EdgeEndpointPi082E0LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E0LogY ^ 2))))) + ((q11EdgeEndpointPi082E0LogUp - q11EdgeEndpointPi082E0LogDown) / q11EdgeEndpointPi082E0LogDown)) = N3.frac (-2722357836579882556692159635238717537707987951182473452298607597836273987874716181415787434851016942582311997800899667264757683912386949622685724002700512691) (8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpointPi082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (159357311024490733465742636615178905261514922337884416009232008186290438040923397794546561110665055380267878485412169174784826238065825257587616933478400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2722357836579882556692159635238717537707987951182473452298607597836273987874716181415787434851016942582311997800899667264757683912386949622685724002700512691 : Int) * 200000000000000000000 + (-693147180559945309417 : Int) * 8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920) * (159357311024490733465742636615178905261514922337884416009232008186290438040923397794546561110665055380267878485412169174784826238065825257587616933478400000000000000000000 : Int) = (-604215209167470551291389597981608369959541855394950600386515435289983904947137241529406166339749538889102222174006884949625736314030825313662863823279887587971873523164839 : Int) * 8354912588240819766728727546569891788174913560268474470064823110797384117959964638290722743158836055520988547535977535230958697870305539265009650681952337920 * 200000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082E0LogY) * q11EdgeEndpointPi082E0LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E0LogY ^ 2))))) + ((q11EdgeEndpointPi082E0LogUp - q11EdgeEndpointPi082E0LogDown) / q11EdgeEndpointPi082E0LogDown)) + ((q11EdgeEndpointPi082E0LogK : Rat) * L2.lo)) = N3.frac (-604215209167470551291389597981608369959541855394950600386515435289983904947137241529406166339749538889102222174006884949625736314030825313662863823279887587971873523164839) (159357311024490733465742636615178905261514922337884416009232008186290438040923397794546561110665055380267878485412169174784826238065825257587616933478400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (159357311024490733465742636615178905261514922337884416009232008186290438040923397794546561110665055380267878485412169174784826238065825257587616933478400000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-4168880887388 : Int) * 159357311024490733465742636615178905261514922337884416009232008186290438040923397794546561110665055380267878485412169174784826238065825257587616933478400000000000000000000 ≤ (-604215209200930892717448906509558399728712642280585497181153124168848764141725286933087413755173045345815342853280857030272244430755724176252954051299005955478378502363481 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-604215209200930892717448906509558399728712642280585497181153124168848764141725286933087413755173045345815342853280857030272244430755724176252954051299005955478378502363481 : Int) * 1099511627776 < ((-4168880887388 : Int)+1) * 159357311024490733465742636615178905261514922337884416009232008186290438040923397794546561110665055380267878485412169174784826238065825257587616933478400000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082E0LogY) * q11EdgeEndpointPi082E0LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E0LogY ^ 2))))) + ((q11EdgeEndpointPi082E0LogK : Rat) * L2.hi))) = N3.frac (-4168880887388) 1099511627776 := root129_rdn_cert (-4168880887388 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (159357311024490733465742636615178905261514922337884416009232008186290438040923397794546561110665055380267878485412169174784826238065825257587616933478400000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-4168880887157 : Int)-1) * 159357311024490733465742636615178905261514922337884416009232008186290438040923397794546561110665055380267878485412169174784826238065825257587616933478400000000000000000000 < (-604215209167470551291389597981608369959541855394950600386515435289983904947137241529406166339749538889102222174006884949625736314030825313662863823279887587971873523164839 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-604215209167470551291389597981608369959541855394950600386515435289983904947137241529406166339749538889102222174006884949625736314030825313662863823279887587971873523164839 : Int) * 1099511627776 ≤ (-4168880887157 : Int) * 159357311024490733465742636615178905261514922337884416009232008186290438040923397794546561110665055380267878485412169174784826238065825257587616933478400000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082E0LogY) * q11EdgeEndpointPi082E0LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E0LogY ^ 2))))) + ((q11EdgeEndpointPi082E0LogUp - q11EdgeEndpointPi082E0LogDown) / q11EdgeEndpointPi082E0LogDown)) + ((q11EdgeEndpointPi082E0LogK : Rat) * L2.lo))) = N3.frac (-4168880887157) 1099511627776 := root129_rup_cert (-4168880887157 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpointPi082E0LogPositive.lo = N3.frac (-1042220221847) (274877906944) := by simp only [q11EdgeEndpointPi082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpointPi082E0LogPositive.hi = N3.frac (-4168880887157) (1099511627776) := by simp only [q11EdgeEndpointPi082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-4168880887388 : Int) * 274877906944 = (-1042220221847 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082E0LogY) * q11EdgeEndpointPi082E0LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E0LogY ^ 2))))) + ((q11EdgeEndpointPi082E0LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-4168880887157 : Int) * 1099511627776 = (-4168880887157 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082E0LogY * q11EdgeEndpointPi082E0LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082E0LogY) * q11EdgeEndpointPi082E0LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E0LogY ^ 2))))) + ((q11EdgeEndpointPi082E0LogUp - q11EdgeEndpointPi082E0LogDown) / q11EdgeEndpointPi082E0LogDown)) + ((q11EdgeEndpointPi082E0LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpointPi082E0LogValue : QI := ⟨((-1042220221847 : Rat) / 274877906944), ((-4168880887157 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082E0LogValue_exact : logI q11EdgeEndpointPi082E0LogArgument = q11EdgeEndpointPi082E0LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082E0LogArgument q11EdgeEndpointPi082E0LogK q11EdgeEndpointPi082E0LogPositive q11EdgeEndpointPi082E0LogValue q11EdgeEndpointPi082E0LogK_exact q11EdgeEndpointPi082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E0LogArgument = N3.frac (564001) (25000000) := by simp only [q11EdgeEndpointPi082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (564001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082E0LogPositive.lo = N3.frac (-1042220221847) (274877906944) := by simp only [q11EdgeEndpointPi082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082E0LogPositive.hi = N3.frac (-4168880887157) (1099511627776) := by simp only [q11EdgeEndpointPi082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082E0LogValue.lo = N3.frac (-1042220221847) (274877906944) := by simp only [q11EdgeEndpointPi082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082E0LogValue.hi = N3.frac (-4168880887157) (1099511627776) := by simp only [q11EdgeEndpointPi082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1042220221847 : Int) * 274877906944 = (-1042220221847 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082E0LogPositive.lo = q11EdgeEndpointPi082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-4168880887157 : Int) * 1099511627776 = (-4168880887157 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082E0LogPositive.hi = q11EdgeEndpointPi082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082E0AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082E0AtanArgument = q11EdgeEndpointPi082E0AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082E0AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082E0AtanArgument = q11EdgeEndpointPi082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082E0AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082E0AtanMagnitude = q11EdgeEndpointPi082E0AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082E0AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082E0AtanMagnitude = q11EdgeEndpointPi082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082E0AtanIndex_exact : atIdx q11EdgeEndpointPi082E0AtanReduced = q11EdgeEndpointPi082E0AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082E0AtanIndex]
theorem q11EdgeEndpointPi082E0AtanRatio_exact : (q11EdgeEndpointPi082E0AtanReduced - (q11EdgeEndpointPi082E0AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082E0AtanReduced * ((q11EdgeEndpointPi082E0AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082E0AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082E0AtanReduced - ((q11EdgeEndpointPi082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082E0AtanReduced * ((q11EdgeEndpointPi082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082E0AtanReduced * ((q11EdgeEndpointPi082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082E0AtanReduced - ((q11EdgeEndpointPi082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082E0AtanReduced * ((q11EdgeEndpointPi082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082E0AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082E0AtanReduced - ((q11EdgeEndpointPi082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082E0AtanReduced * ((q11EdgeEndpointPi082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082E0AtanDown_exact : rdn q11EdgeEndpointPi082E0AtanRatio = q11EdgeEndpointPi082E0AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082E0AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082E0AtanRatio) = q11EdgeEndpointPi082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082E0AtanUp_exact : rup q11EdgeEndpointPi082E0AtanRatio = q11EdgeEndpointPi082E0AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082E0AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082E0AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082E0AtanRatio) = q11EdgeEndpointPi082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082E0AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082E0AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082E0AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082E0AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E0AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082E0AtanH6_exact : hsum (-q11EdgeEndpointPi082E0AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082E0AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082E0AtanH5_exact : hsum (-q11EdgeEndpointPi082E0AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082E0AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH6)) = q11EdgeEndpointPi082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082E0AtanDown ^ 2) 5 0 q11EdgeEndpointPi082E0AtanH6 q11EdgeEndpointPi082E0AtanH5 q11EdgeEndpointPi082E0AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082E0AtanH4_exact : hsum (-q11EdgeEndpointPi082E0AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082E0AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E0AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH5)) = q11EdgeEndpointPi082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082E0AtanDown ^ 2) 4 1 q11EdgeEndpointPi082E0AtanH5 q11EdgeEndpointPi082E0AtanH4 q11EdgeEndpointPi082E0AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082E0AtanH3_exact : hsum (-q11EdgeEndpointPi082E0AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082E0AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E0AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082E0AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH4)) = q11EdgeEndpointPi082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082E0AtanDown ^ 2) 3 2 q11EdgeEndpointPi082E0AtanH4 q11EdgeEndpointPi082E0AtanH3 q11EdgeEndpointPi082E0AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082E0AtanH2_exact : hsum (-q11EdgeEndpointPi082E0AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082E0AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E0AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082E0AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH3)) = q11EdgeEndpointPi082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082E0AtanDown ^ 2) 2 3 q11EdgeEndpointPi082E0AtanH3 q11EdgeEndpointPi082E0AtanH2 q11EdgeEndpointPi082E0AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082E0AtanH1_exact : hsum (-q11EdgeEndpointPi082E0AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082E0AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E0AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082E0AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH2)) = q11EdgeEndpointPi082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082E0AtanDown ^ 2) 1 4 q11EdgeEndpointPi082E0AtanH2 q11EdgeEndpointPi082E0AtanH1 q11EdgeEndpointPi082E0AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082E0AtanH0_exact : hsum (-q11EdgeEndpointPi082E0AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082E0AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E0AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082E0AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082E0AtanDown ^ 2)) * q11EdgeEndpointPi082E0AtanH1)) = q11EdgeEndpointPi082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082E0AtanDown ^ 2) 0 5 q11EdgeEndpointPi082E0AtanH1 q11EdgeEndpointPi082E0AtanH0 q11EdgeEndpointPi082E0AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082E0AtanP0_exact : (q11EdgeEndpointPi082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082E0AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082E0AtanP1_exact : (q11EdgeEndpointPi082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082E0AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge10 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E0AtanP0 * (q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E0AtanP0 * (q11EdgeEndpointPi082E0AtanDown ^ 2)) = q11EdgeEndpointPi082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E0AtanDown ^ 2) 0 q11EdgeEndpointPi082E0AtanP0 q11EdgeEndpointPi082E0AtanP1 q11EdgeEndpointPi082E0AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082E0AtanP2_exact : (q11EdgeEndpointPi082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082E0AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge10 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E0AtanP1 * (q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E0AtanP1 * (q11EdgeEndpointPi082E0AtanDown ^ 2)) = q11EdgeEndpointPi082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E0AtanDown ^ 2) 1 q11EdgeEndpointPi082E0AtanP1 q11EdgeEndpointPi082E0AtanP2 q11EdgeEndpointPi082E0AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082E0AtanP3_exact : (q11EdgeEndpointPi082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082E0AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge10 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E0AtanP2 * (q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E0AtanP2 * (q11EdgeEndpointPi082E0AtanDown ^ 2)) = q11EdgeEndpointPi082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E0AtanDown ^ 2) 2 q11EdgeEndpointPi082E0AtanP2 q11EdgeEndpointPi082E0AtanP3 q11EdgeEndpointPi082E0AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082E0AtanP4_exact : (q11EdgeEndpointPi082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082E0AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge10 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E0AtanP3 * (q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E0AtanP3 * (q11EdgeEndpointPi082E0AtanDown ^ 2)) = q11EdgeEndpointPi082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E0AtanDown ^ 2) 3 q11EdgeEndpointPi082E0AtanP3 q11EdgeEndpointPi082E0AtanP4 q11EdgeEndpointPi082E0AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082E0AtanP5_exact : (q11EdgeEndpointPi082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082E0AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge10 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E0AtanP4 * (q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E0AtanP4 * (q11EdgeEndpointPi082E0AtanDown ^ 2)) = q11EdgeEndpointPi082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E0AtanDown ^ 2) 4 q11EdgeEndpointPi082E0AtanP4 q11EdgeEndpointPi082E0AtanP5 q11EdgeEndpointPi082E0AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082E0AtanP6_exact : (q11EdgeEndpointPi082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082E0AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082E0AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E0AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanDown) := pow_two q11EdgeEndpointPi082E0AtanDown
  have hBridge10 : (q11EdgeEndpointPi082E0AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E0AtanP5 * (q11EdgeEndpointPi082E0AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E0AtanP5 * (q11EdgeEndpointPi082E0AtanDown ^ 2)) = q11EdgeEndpointPi082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E0AtanDown ^ 2) 5 q11EdgeEndpointPi082E0AtanP5 q11EdgeEndpointPi082E0AtanP6 q11EdgeEndpointPi082E0AtanP5_exact hBridge19
def q11EdgeEndpointPi082E0AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082E0AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082E0AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082E0AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082E0AtanSeries_exact : atser q11EdgeEndpointPi082E0AtanRatio = q11EdgeEndpointPi082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082E0AtanRatio q11EdgeEndpointPi082E0AtanDown q11EdgeEndpointPi082E0AtanUp q11EdgeEndpointPi082E0AtanH0 q11EdgeEndpointPi082E0AtanP6 q11EdgeEndpointPi082E0AtanSeries
    q11EdgeEndpointPi082E0AtanDown_exact q11EdgeEndpointPi082E0AtanUp_exact q11EdgeEndpointPi082E0AtanH0_exact q11EdgeEndpointPi082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E0AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082E0AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082E0AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082E0AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanH0) - ((q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanH0) + ((q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082E0AtanUp - q11EdgeEndpointPi082E0AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanH0) + ((q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082E0AtanUp - q11EdgeEndpointPi082E0AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082E0AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082E0AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanH0) - ((q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanH0) + ((q11EdgeEndpointPi082E0AtanDown * q11EdgeEndpointPi082E0AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082E0AtanUp - q11EdgeEndpointPi082E0AtanDown)) = q11EdgeEndpointPi082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082E0AtanShifted_exact : atanS q11EdgeEndpointPi082E0AtanReduced = q11EdgeEndpointPi082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082E0AtanReduced q11EdgeEndpointPi082E0AtanRatio q11EdgeEndpointPi082E0AtanIndex q11EdgeEndpointPi082E0AtanSeries q11EdgeEndpointPi082E0AtanShifted
    q11EdgeEndpointPi082E0AtanIndex_exact q11EdgeEndpointPi082E0AtanRatio_exact q11EdgeEndpointPi082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E0AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082E0AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082E0AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082E0AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082E0AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082E0AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082E0AtanSeries.lo) = q11EdgeEndpointPi082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082E0AtanSeries.hi) = q11EdgeEndpointPi082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082E0AtanPositive_exact : atanP q11EdgeEndpointPi082E0AtanMagnitude = q11EdgeEndpointPi082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082E0AtanMagnitude q11EdgeEndpointPi082E0AtanReduced q11EdgeEndpointPi082E0AtanShifted q11EdgeEndpointPi082E0AtanPositive
    q11EdgeEndpointPi082E0AtanReduced_exact q11EdgeEndpointPi082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E0AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082E0AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082E0AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082E0AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082E0AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082E0AtanShifted.lo = q11EdgeEndpointPi082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082E0AtanShifted.hi = q11EdgeEndpointPi082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082E0AtanValue_exact : atanI q11EdgeEndpointPi082E0AtanArgument = q11EdgeEndpointPi082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082E0AtanArgument q11EdgeEndpointPi082E0AtanMagnitude q11EdgeEndpointPi082E0AtanPositive q11EdgeEndpointPi082E0AtanValue
    q11EdgeEndpointPi082E0AtanMagnitude_exact q11EdgeEndpointPi082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E0AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082E0AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082E0AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082E0AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082E0AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082E0AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082E0AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082E0AtanPositive.lo) = q11EdgeEndpointPi082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082E0AtanPositive.hi) = q11EdgeEndpointPi082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082E0 : EV := ⟨⟨((478229601117 : Rat) / 1099511627776), ((478229601135 : Rat) / 1099511627776)⟩, ⟨((-1042220221847 : Rat) / 549755813888), ((-4168880887157 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082E0AtU_exact : edge q11EdgeEndpointPi082E0U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082E0 := by
  refine q11Edge082_exact q11EdgeEndpointPi082E0U q11EdgeEndpointPi082Y q11EdgeEndpointPi082E0LogArgument q11EdgeEndpointPi082E0AtanArgument q11EdgeEndpointPi082E0LogValue q11EdgeEndpointPi082E0AtanValue q11EdgeEndpointPi082E0
    q11EdgeEndpointPi082E0LogArgument_exact q11EdgeEndpointPi082E0AtanArgument_exact q11EdgeEndpointPi082E0LogValue_exact q11EdgeEndpointPi082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E0U = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (5000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-751 : Int) * 1 < (0 : Int) * 5000 := by decide +kernel
  have hBridge19 : q11EdgeEndpointPi082E0U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082E0LogValue.lo = N3.frac (-1042220221847) (274877906944) := by simp only [q11EdgeEndpointPi082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082E0LogValue.hi = N3.frac (-4168880887157) (1099511627776) := by simp only [q11EdgeEndpointPi082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1042220221847 : Int) * (549755813888 : Int) = (-1042220221847 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.lo) = N3.frac (-1042220221847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-4168880887157 : Int) * (2199023255552 : Int) = (-4168880887157 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.hi) = N3.frac (-4168880887157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082E0AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082E0AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-4168880887157 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-6367904142709 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.hi) - (1 : Rat)) = N3.frac (-6367904142709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-751 : Int) * (-6367904142709 : Int) * (10995116277760000 : Int) = (4782296011174459 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.hi) - (1 : Rat))) = N3.frac (4782296011174459) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E0AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4782296011174459 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (4782296011174459 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E0AtanValue.lo)) = N3.frac (4782296011174459) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1042220221847 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1591976035735 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1591976035735) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (549755813888000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-751 : Int) * (-1591976035735 : Int) * (549755813888000 : Int) = (239114800567397 : Int) * 5000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.lo) - (1 : Rat))) = N3.frac (239114800567397) (549755813888000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E0AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549755813888000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (549755813888000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((239114800567397 : Int) * 1 + (0 : Int) * 549755813888000) * (549755813888000 : Int) = (239114800567397 : Int) * 549755813888000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E0AtanValue.hi)) = N3.frac (239114800567397) (549755813888000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt79 : (478229601117 : Int) * 10995116277760000 ≤ (4782296011174459 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (4782296011174459 : Int) * 1099511627776 < ((478229601117 : Int)+1) * 10995116277760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E0AtanValue.lo))) = N3.frac (478229601117) 1099511627776 := root129_rdn_cert (478229601117 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (549755813888000 : Nat) := by decide +kernel
  have hInt83 : ((478229601135 : Int)-1) * 549755813888000 < (239114800567397 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (239114800567397 : Int) * 1099511627776 ≤ (478229601135 : Int) * 549755813888000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E0AtanValue.hi))) = N3.frac (478229601135) 1099511627776 := root129_rup_cert (478229601135 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082E0.g.lo = N3.frac (478229601117) (1099511627776) := by simp only [q11EdgeEndpointPi082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (478229601117 : Int) * 1099511627776 = (478229601117 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E0AtanValue.lo))) = q11EdgeEndpointPi082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082E0.g.hi = N3.frac (478229601135) (1099511627776) := by simp only [q11EdgeEndpointPi082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (478229601135 : Int) * 1099511627776 = (478229601135 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E0AtanValue.hi))) = q11EdgeEndpointPi082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082E0.l.lo = N3.frac (-1042220221847) (549755813888) := by simp only [q11EdgeEndpointPi082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1042220221847 : Int) * 549755813888 = (-1042220221847 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.lo) = q11EdgeEndpointPi082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082E0.l.hi = N3.frac (-4168880887157) (2199023255552) := by simp only [q11EdgeEndpointPi082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-4168880887157 : Int) * 2199023255552 = (-4168880887157 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E0LogValue.hi) = q11EdgeEndpointPi082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082E0.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082E0AtanValue.lo = q11EdgeEndpointPi082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082E0.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082E0AtanValue.hi = q11EdgeEndpointPi082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082E0_exact : edge (q11EdgeEndpointPi082X) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082E0 := by
  rw [q11EdgeEndpointPi082E0U_exact]
  exact q11EdgeEndpointPi082E0AtU_exact

end Li2Lean.P0.Q11Data
end
