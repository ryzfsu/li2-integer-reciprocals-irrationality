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

def q11EdgeEndpointPi082E2U : Rat := ((-10751 : Rat) / 5000)
def q11EdgeEndpointPi082E2LogArgument : Rat := ((115584001 : Rat) / 25000000)
def q11EdgeEndpointPi082E2AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082E2U_exact : q11EdgeEndpointPi082X - 2 = q11EdgeEndpointPi082E2U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 1 - (2 : Int) * 5000) * (5000 : Int) = (-10751 : Int) * 5000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X - (2 : Rat)) = N3.frac (-10751) (5000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082E2U = N3.frac (-10751) (5000) := by simp only [q11EdgeEndpointPi082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-10751 : Int) * 5000 = (-10751 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X - (2 : Rat)) = q11EdgeEndpointPi082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082E2LogArgument_exact : q11EdgeEndpointPi082E2U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082E2LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082E2U = N3.frac (-10751) (5000) := by simp only [q11EdgeEndpointPi082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10751 : Int) * (-10751 : Int) * (25000000 : Int) = (115584001 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2U * q11EdgeEndpointPi082E2U) = N3.frac (115584001) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2U ^ 2) = (q11EdgeEndpointPi082E2U * q11EdgeEndpointPi082E2U) := pow_two q11EdgeEndpointPi082E2U
  have hBridge8 : (q11EdgeEndpointPi082E2U ^ 2) = N3.frac (115584001) (25000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115584001 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (115584001 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082E2U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (115584001) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082E2LogArgument = N3.frac (115584001) (25000000) := by simp only [q11EdgeEndpointPi082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (115584001 : Int) * 25000000 = (115584001 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082E2U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082E2AtanArgument_exact : q11EdgeEndpointPi082E2U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082E2AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082E2U = N3.frac (-10751) (5000) := by simp only [q11EdgeEndpointPi082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082E2U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082E2U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082E2AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082E2U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082E2AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082E2LogK : Int := 2
def q11EdgeEndpointPi082E2LogDown : Rat := ((1270859530843 : Rat) / 1099511627776)
def q11EdgeEndpointPi082E2LogUp : Rat := ((317714882711 : Rat) / 274877906944)
def q11EdgeEndpointPi082E2LogY : Rat := ((171347903067 : Rat) / 2370371158619)
theorem q11EdgeEndpointPi082E2LogK_exact : logRed q11EdgeEndpointPi082E2LogArgument = q11EdgeEndpointPi082E2LogK := by
  have hBridge1 : q11EdgeEndpointPi082E2LogArgument = N3.frac (115584001) (25000000) := by simp only [q11EdgeEndpointPi082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-9583999 : Int) * 115584001 + (44310278 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082E2LogArgument.num = (115584001 : Int) ∧ q11EdgeEndpointPi082E2LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (-9583999) (44310278) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 26 ≤ 115584001 := by decide +kernel
  have hInt6 : (115584001 : Nat) < 2 ^ (26 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 115584001 = 26 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 24 ≤ 25000000 := by decide +kernel
  have hInt9 : (25000000 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 25000000 = 24 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (115584001 : Int) * 1 * (100000000 : Int) = (115584001 : Int) * 25000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082E2LogArgument / pow2z (2 : Int)) = N3.frac (115584001) (100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (115584001 : Int) * 3 ≤ (4 : Int) * 100000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpointPi082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 100000000 ≤ (115584001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (26 : Int) - 24 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 115584001 : Int) - (Nat.log2 25000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpointPi082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeEndpointPi082E2LogDown_exact : rdn (q11EdgeEndpointPi082E2LogArgument / pow2z q11EdgeEndpointPi082E2LogK) = q11EdgeEndpointPi082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeEndpointPi082E2LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E2LogArgument = N3.frac (115584001) (25000000) := by simp only [q11EdgeEndpointPi082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (115584001 : Int) * 1 * (100000000 : Int) = (115584001 : Int) * 25000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2LogArgument / pow2z q11EdgeEndpointPi082E2LogK) = N3.frac (115584001) (100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100000000 : Nat) := by decide +kernel
  have hInt17 : (1270859530843 : Int) * 100000000 ≤ (115584001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (115584001 : Int) * 1099511627776 < ((1270859530843 : Int)+1) * 100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpointPi082E2LogArgument / pow2z q11EdgeEndpointPi082E2LogK)) = N3.frac (1270859530843) 1099511627776 := root129_rdn_cert (1270859530843 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082E2LogDown = N3.frac (1270859530843) (1099511627776) := by simp only [q11EdgeEndpointPi082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1270859530843 : Int) * 1099511627776 = (1270859530843 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpointPi082E2LogArgument / pow2z q11EdgeEndpointPi082E2LogK)) = q11EdgeEndpointPi082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082E2LogUp_exact : rup (q11EdgeEndpointPi082E2LogArgument / pow2z q11EdgeEndpointPi082E2LogK) = q11EdgeEndpointPi082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeEndpointPi082E2LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E2LogArgument = N3.frac (115584001) (25000000) := by simp only [q11EdgeEndpointPi082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (115584001 : Int) * 1 * (100000000 : Int) = (115584001 : Int) * 25000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2LogArgument / pow2z q11EdgeEndpointPi082E2LogK) = N3.frac (115584001) (100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100000000 : Nat) := by decide +kernel
  have hInt17 : ((1270859530844 : Int)-1) * 100000000 < (115584001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (115584001 : Int) * 1099511627776 ≤ (1270859530844 : Int) * 100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpointPi082E2LogArgument / pow2z q11EdgeEndpointPi082E2LogK)) = N3.frac (1270859530844) 1099511627776 := root129_rup_cert (1270859530844 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082E2LogUp = N3.frac (317714882711) (274877906944) := by simp only [q11EdgeEndpointPi082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1270859530844 : Int) * 274877906944 = (317714882711 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpointPi082E2LogArgument / pow2z q11EdgeEndpointPi082E2LogK)) = q11EdgeEndpointPi082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082E2LogY_exact : logCoordinate q11EdgeEndpointPi082E2LogDown = q11EdgeEndpointPi082E2LogY := by
  have hBridge1 : q11EdgeEndpointPi082E2LogDown = N3.frac (1270859530843) (1099511627776) := by simp only [q11EdgeEndpointPi082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1270859530843 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (171347903067 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082E2LogDown - (1 : Rat)) = N3.frac (171347903067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1270859530843 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2370371158619 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082E2LogDown + (1 : Rat)) = N3.frac (2370371158619) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (171347903067 : Int) * 1099511627776 * (2370371158619 : Int) = (171347903067 : Int) * 1099511627776 * (2370371158619 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082E2LogDown - (1 : Rat)) / (q11EdgeEndpointPi082E2LogDown + (1 : Rat))) = N3.frac (171347903067) (2370371158619) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082E2LogDown = ((q11EdgeEndpointPi082E2LogDown - (1 : Rat)) / (q11EdgeEndpointPi082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082E2LogDown = N3.frac (171347903067) (2370371158619) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (171347903067 : Int) * 2370371158619 = (171347903067 : Int) * 2370371158619 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082E2LogDown = q11EdgeEndpointPi082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082E2LogH0 : Rat := ((196331402348625093047881782244965601008209221159526018430778255974433751835192957041344296806113729936373428680994512769610372 : Rat) / 195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035)
def q11EdgeEndpointPi082E2LogH1 : Rat := ((34991573270810399688838974406228177506396354607305980592899353604779237083014153649632074081015486499 : Rat) / 104645397747492485487704481466900504287516991137163164945325077031408369968257715661561610046465055305)
def q11EdgeEndpointPi082E2LogH2 : Rat := ((1246294655206228175951851287813790941085257381861281457299248832762492111392 : Rat) / 6208206723710979719144717840457849742227168066475609240940685487627598899835)
def q11EdgeEndpointPi082E2LogH3 : Rat := ((31698188004961405698388520526543854533373657200565 : Rat) / 220985336501836308064099506418111649511797485879447)
def q11EdgeEndpointPi082E2LogH4 : Rat := ((5642681332791791571810652 : Rat) / 50567934866515024121884449)
def q11EdgeEndpointPi082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082E2LogP1 : Rat := ((29360103885458028006489 : Rat) / 5618659429612780457987161)
def q11EdgeEndpointPi082E2LogP2 : Rat := ((862015700164887592930722777874258287426107121 : Rat) / 31569333785976615437728500916873092787399640839921)
def q11EdgeEndpointPi082E2LogP3 : Rat := ((25308870507736938690502355379308831469184345214197532104525397108169 : Rat) / 177377334963170849118420509727367135492204801899303121169733871075074254281)
def q11EdgeEndpointPi082E2LogP4 : Rat := ((743071067330761387710172012052934279425553401221044694172794021046419766549490732566908641 : Rat) / 996622835690404623692423633018100040833495153687268237574524543156270190173883006300586762347286241)
def q11EdgeEndpointPi082E2LogP5 : Rat := ((21816643731109331358966574677893047874199753551813175981588175278335696273569605857412538419459971679646618171449 : Rat) / 5599684293519320661429462092443715422101670802578222275893317789708474046277431594990573995762809968538630373375301569951801)
def q11EdgeEndpointPi082E2LogP6 : Rat := ((640538926377396608828587604780403491960683275539204529306727759625735400186722219426047497847750596669521023315032318436424347886532561 : Rat) / 31462718958636911733981445204222065465913473063332366395170576672852364699835385486553228376976756771823109670467397515431750590741047157848246826961)
theorem q11EdgeEndpointPi082E2LogH6_exact : hsum (q11EdgeEndpointPi082E2LogY ^ 2) 6 0 = q11EdgeEndpointPi082E2LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge8 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082E2LogH5_exact : hsum (q11EdgeEndpointPi082E2LogY ^ 2) 5 1 = q11EdgeEndpointPi082E2LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge8 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29360103885458028006489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5618659429612780457987161 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH6)) = q11EdgeEndpointPi082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082E2LogY ^ 2) 5 0 q11EdgeEndpointPi082E2LogH6 q11EdgeEndpointPi082E2LogH5 q11EdgeEndpointPi082E2LogH6_exact hBridge32
theorem q11EdgeEndpointPi082E2LogH4_exact : hsum (q11EdgeEndpointPi082E2LogY ^ 2) 4 2 = q11EdgeEndpointPi082E2LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge8 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E2LogH4 = N3.frac (5642681332791791571810652) (50567934866515024121884449) := by simp only [q11EdgeEndpointPi082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29360103885458028006489 : Int) * (1 : Int) * (5618659429612780457987161 : Int) = (2669100353223457091499 : Int) * 5618659429612780457987161 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH5) = N3.frac (2669100353223457091499) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50567934866515024121884449 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5618659429612780457987161 + (2669100353223457091499 : Int) * 9) * (50567934866515024121884449 : Int) = (5642681332791791571810652 : Int) * 9 * 5618659429612780457987161 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH5)) = N3.frac (5642681332791791571810652) (50567934866515024121884449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50567934866515024121884449 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50567934866515024121884449 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5642681332791791571810652 : Int) * 50567934866515024121884449 = (5642681332791791571810652 : Int) * 50567934866515024121884449 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH5)) = q11EdgeEndpointPi082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082E2LogY ^ 2) 4 1 q11EdgeEndpointPi082E2LogH5 q11EdgeEndpointPi082E2LogH4 q11EdgeEndpointPi082E2LogH5_exact hBridge32
theorem q11EdgeEndpointPi082E2LogH3_exact : hsum (q11EdgeEndpointPi082E2LogY ^ 2) 3 3 = q11EdgeEndpointPi082E2LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge8 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E2LogH3 = N3.frac (31698188004961405698388520526543854533373657200565) (220985336501836308064099506418111649511797485879447) := by simp only [q11EdgeEndpointPi082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082E2LogH4 = N3.frac (5642681332791791571810652) (50567934866515024121884449) := by simp only [q11EdgeEndpointPi082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50567934866515024121884449 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31569333785976615437728500916873092787399640839921 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29360103885458028006489 : Int) * (5642681332791791571810652 : Int) * (31569333785976615437728500916873092787399640839921 : Int) = (18407745569255751522859944238680249424859480092 : Int) * 5618659429612780457987161 * 50567934866515024121884449 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH4) = N3.frac (18407745569255751522859944238680249424859480092) (31569333785976615437728500916873092787399640839921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31569333785976615437728500916873092787399640839921 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (220985336501836308064099506418111649511797485879447 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31569333785976615437728500916873092787399640839921 + (18407745569255751522859944238680249424859480092 : Int) * 7) * (220985336501836308064099506418111649511797485879447 : Int) = (31698188004961405698388520526543854533373657200565 : Int) * 7 * 31569333785976615437728500916873092787399640839921 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH4)) = N3.frac (31698188004961405698388520526543854533373657200565) (220985336501836308064099506418111649511797485879447) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (220985336501836308064099506418111649511797485879447 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (220985336501836308064099506418111649511797485879447 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31698188004961405698388520526543854533373657200565 : Int) * 220985336501836308064099506418111649511797485879447 = (31698188004961405698388520526543854533373657200565 : Int) * 220985336501836308064099506418111649511797485879447 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH4)) = q11EdgeEndpointPi082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082E2LogY ^ 2) 3 2 q11EdgeEndpointPi082E2LogH4 q11EdgeEndpointPi082E2LogH3 q11EdgeEndpointPi082E2LogH4_exact hBridge32
theorem q11EdgeEndpointPi082E2LogH2_exact : hsum (q11EdgeEndpointPi082E2LogY ^ 2) 2 4 = q11EdgeEndpointPi082E2LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge8 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E2LogH2 = N3.frac (1246294655206228175951851287813790941085257381861281457299248832762492111392) (6208206723710979719144717840457849742227168066475609240940685487627598899835) := by simp only [q11EdgeEndpointPi082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082E2LogH3 = N3.frac (31698188004961405698388520526543854533373657200565) (220985336501836308064099506418111649511797485879447) := by simp only [q11EdgeEndpointPi082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (220985336501836308064099506418111649511797485879447 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1241641344742195943828943568091569948445433613295121848188137097525519779967 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29360103885458028006489 : Int) * (31698188004961405698388520526543854533373657200565 : Int) * (1241641344742195943828943568091569948445433613295121848188137097525519779967 : Int) = (930662092806446424581543944444198527964753713231921822222347047394466285 : Int) * 5618659429612780457987161 * 220985336501836308064099506418111649511797485879447 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH3) = N3.frac (930662092806446424581543944444198527964753713231921822222347047394466285) (1241641344742195943828943568091569948445433613295121848188137097525519779967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1241641344742195943828943568091569948445433613295121848188137097525519779967 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6208206723710979719144717840457849742227168066475609240940685487627598899835 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1241641344742195943828943568091569948445433613295121848188137097525519779967 + (930662092806446424581543944444198527964753713231921822222347047394466285 : Int) * 5) * (6208206723710979719144717840457849742227168066475609240940685487627598899835 : Int) = (1246294655206228175951851287813790941085257381861281457299248832762492111392 : Int) * 5 * 1241641344742195943828943568091569948445433613295121848188137097525519779967 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH3)) = N3.frac (1246294655206228175951851287813790941085257381861281457299248832762492111392) (6208206723710979719144717840457849742227168066475609240940685487627598899835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6208206723710979719144717840457849742227168066475609240940685487627598899835 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6208206723710979719144717840457849742227168066475609240940685487627598899835 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1246294655206228175951851287813790941085257381861281457299248832762492111392 : Int) * 6208206723710979719144717840457849742227168066475609240940685487627598899835 = (1246294655206228175951851287813790941085257381861281457299248832762492111392 : Int) * 6208206723710979719144717840457849742227168066475609240940685487627598899835 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH3)) = q11EdgeEndpointPi082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082E2LogY ^ 2) 2 3 q11EdgeEndpointPi082E2LogH3 q11EdgeEndpointPi082E2LogH2 q11EdgeEndpointPi082E2LogH3_exact hBridge32
theorem q11EdgeEndpointPi082E2LogH1_exact : hsum (q11EdgeEndpointPi082E2LogY ^ 2) 1 5 = q11EdgeEndpointPi082E2LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge8 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E2LogH1 = N3.frac (34991573270810399688838974406228177506396354607305980592899353604779237083014153649632074081015486499) (104645397747492485487704481466900504287516991137163164945325077031408369968257715661561610046465055305) := by simp only [q11EdgeEndpointPi082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082E2LogH2 = N3.frac (1246294655206228175951851287813790941085257381861281457299248832762492111392) (6208206723710979719144717840457849742227168066475609240940685487627598899835) := by simp only [q11EdgeEndpointPi082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6208206723710979719144717840457849742227168066475609240940685487627598899835 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (34881799249164161829234827155633501429172330379054388315108359010469456656085905220520536682155018435 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29360103885458028006489 : Int) * (1246294655206228175951851287813790941085257381861281457299248832762492111392 : Int) * (34881799249164161829234827155633501429172330379054388315108359010469456656085905220520536682155018435 : Int) = (36591340548745953201382416864892025741341409417197425930331531436593475642749476370512466286822688 : Int) * 5618659429612780457987161 * 6208206723710979719144717840457849742227168066475609240940685487627598899835 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH2) = N3.frac (36591340548745953201382416864892025741341409417197425930331531436593475642749476370512466286822688) (34881799249164161829234827155633501429172330379054388315108359010469456656085905220520536682155018435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34881799249164161829234827155633501429172330379054388315108359010469456656085905220520536682155018435 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (104645397747492485487704481466900504287516991137163164945325077031408369968257715661561610046465055305 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 34881799249164161829234827155633501429172330379054388315108359010469456656085905220520536682155018435 + (36591340548745953201382416864892025741341409417197425930331531436593475642749476370512466286822688 : Int) * 3) * (104645397747492485487704481466900504287516991137163164945325077031408369968257715661561610046465055305 : Int) = (34991573270810399688838974406228177506396354607305980592899353604779237083014153649632074081015486499 : Int) * 3 * 34881799249164161829234827155633501429172330379054388315108359010469456656085905220520536682155018435 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH2)) = N3.frac (34991573270810399688838974406228177506396354607305980592899353604779237083014153649632074081015486499) (104645397747492485487704481466900504287516991137163164945325077031408369968257715661561610046465055305) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104645397747492485487704481466900504287516991137163164945325077031408369968257715661561610046465055305 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104645397747492485487704481466900504287516991137163164945325077031408369968257715661561610046465055305 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34991573270810399688838974406228177506396354607305980592899353604779237083014153649632074081015486499 : Int) * 104645397747492485487704481466900504287516991137163164945325077031408369968257715661561610046465055305 = (34991573270810399688838974406228177506396354607305980592899353604779237083014153649632074081015486499 : Int) * 104645397747492485487704481466900504287516991137163164945325077031408369968257715661561610046465055305 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH2)) = q11EdgeEndpointPi082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082E2LogY ^ 2) 1 4 q11EdgeEndpointPi082E2LogH2 q11EdgeEndpointPi082E2LogH1 q11EdgeEndpointPi082E2LogH2_exact hBridge32
theorem q11EdgeEndpointPi082E2LogH0_exact : hsum (q11EdgeEndpointPi082E2LogY ^ 2) 0 6 = q11EdgeEndpointPi082E2LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge8 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082E2LogH0 = N3.frac (196331402348625093047881782244965601008209221159526018430778255974433751835192957041344296806113729936373428680994512769610372) (195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035) := by simp only [q11EdgeEndpointPi082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082E2LogH1 = N3.frac (34991573270810399688838974406228177506396354607305980592899353604779237083014153649632074081015486499) (104645397747492485487704481466900504287516991137163164945325077031408369968257715661561610046465055305) := by simp only [q11EdgeEndpointPi082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (104645397747492485487704481466900504287516991137163164945325077031408369968257715661561610046465055305 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29360103885458028006489 : Int) * (34991573270810399688838974406228177506396354607305980592899353604779237083014153649632074081015486499 : Int) * (195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 : Int) = (342452075448869897850609009435561234650743069288238774512133334637160215482851216674206954415381037521365612858957821297337 : Int) * 5618659429612780457987161 * 104645397747492485487704481466900504287516991137163164945325077031408369968257715661561610046465055305 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH1) = N3.frac (342452075448869897850609009435561234650743069288238774512133334637160215482851216674206954415381037521365612858957821297337) (195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 + (342452075448869897850609009435561234650743069288238774512133334637160215482851216674206954415381037521365612858957821297337 : Int) * 1) * (195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 : Int) = (196331402348625093047881782244965601008209221159526018430778255974433751835192957041344296806113729936373428680994512769610372 : Int) * 1 * 195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH1)) = N3.frac (196331402348625093047881782244965601008209221159526018430778255974433751835192957041344296806113729936373428680994512769610372) (195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (196331402348625093047881782244965601008209221159526018430778255974433751835192957041344296806113729936373428680994512769610372 : Int) * 195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 = (196331402348625093047881782244965601008209221159526018430778255974433751835192957041344296806113729936373428680994512769610372 : Int) * 195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082E2LogY ^ 2) * q11EdgeEndpointPi082E2LogH1)) = q11EdgeEndpointPi082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082E2LogY ^ 2) 0 5 q11EdgeEndpointPi082E2LogH1 q11EdgeEndpointPi082E2LogH0 q11EdgeEndpointPi082E2LogH1_exact hBridge32
theorem q11EdgeEndpointPi082E2LogP0_exact : (q11EdgeEndpointPi082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082E2LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082E2LogP1_exact : (q11EdgeEndpointPi082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082E2LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogP1 = N3.frac (29360103885458028006489) (5618659429612780457987161) := by simp only [q11EdgeEndpointPi082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge10 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (29360103885458028006489 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 1 * 5618659429612780457987161 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2LogP0 * (q11EdgeEndpointPi082E2LogY ^ 2)) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29360103885458028006489 : Int) * 5618659429612780457987161 = (29360103885458028006489 : Int) * 5618659429612780457987161 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E2LogP0 * (q11EdgeEndpointPi082E2LogY ^ 2)) = q11EdgeEndpointPi082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E2LogY ^ 2) 0 q11EdgeEndpointPi082E2LogP0 q11EdgeEndpointPi082E2LogP1 q11EdgeEndpointPi082E2LogP0_exact hBridge19
theorem q11EdgeEndpointPi082E2LogP2_exact : (q11EdgeEndpointPi082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082E2LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogP2 = N3.frac (862015700164887592930722777874258287426107121) (31569333785976615437728500916873092787399640839921) := by simp only [q11EdgeEndpointPi082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E2LogP1 = N3.frac (29360103885458028006489) (5618659429612780457987161) := by simp only [q11EdgeEndpointPi082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge10 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge9.trans hBridge8
  have hInt11 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (31569333785976615437728500916873092787399640839921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29360103885458028006489 : Int) * (29360103885458028006489 : Int) * (31569333785976615437728500916873092787399640839921 : Int) = (862015700164887592930722777874258287426107121 : Int) * 5618659429612780457987161 * 5618659429612780457987161 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2LogP1 * (q11EdgeEndpointPi082E2LogY ^ 2)) = N3.frac (862015700164887592930722777874258287426107121) (31569333785976615437728500916873092787399640839921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31569333785976615437728500916873092787399640839921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (31569333785976615437728500916873092787399640839921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (862015700164887592930722777874258287426107121 : Int) * 31569333785976615437728500916873092787399640839921 = (862015700164887592930722777874258287426107121 : Int) * 31569333785976615437728500916873092787399640839921 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E2LogP1 * (q11EdgeEndpointPi082E2LogY ^ 2)) = q11EdgeEndpointPi082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E2LogY ^ 2) 1 q11EdgeEndpointPi082E2LogP1 q11EdgeEndpointPi082E2LogP2 q11EdgeEndpointPi082E2LogP1_exact hBridge19
theorem q11EdgeEndpointPi082E2LogP3_exact : (q11EdgeEndpointPi082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082E2LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogP3 = N3.frac (25308870507736938690502355379308831469184345214197532104525397108169) (177377334963170849118420509727367135492204801899303121169733871075074254281) := by simp only [q11EdgeEndpointPi082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E2LogP2 = N3.frac (862015700164887592930722777874258287426107121) (31569333785976615437728500916873092787399640839921) := by simp only [q11EdgeEndpointPi082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge10 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge9.trans hBridge8
  have hInt11 : (31569333785976615437728500916873092787399640839921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (177377334963170849118420509727367135492204801899303121169733871075074254281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (862015700164887592930722777874258287426107121 : Int) * (29360103885458028006489 : Int) * (177377334963170849118420509727367135492204801899303121169733871075074254281 : Int) = (25308870507736938690502355379308831469184345214197532104525397108169 : Int) * 31569333785976615437728500916873092787399640839921 * 5618659429612780457987161 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2LogP2 * (q11EdgeEndpointPi082E2LogY ^ 2)) = N3.frac (25308870507736938690502355379308831469184345214197532104525397108169) (177377334963170849118420509727367135492204801899303121169733871075074254281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177377334963170849118420509727367135492204801899303121169733871075074254281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (177377334963170849118420509727367135492204801899303121169733871075074254281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25308870507736938690502355379308831469184345214197532104525397108169 : Int) * 177377334963170849118420509727367135492204801899303121169733871075074254281 = (25308870507736938690502355379308831469184345214197532104525397108169 : Int) * 177377334963170849118420509727367135492204801899303121169733871075074254281 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E2LogP2 * (q11EdgeEndpointPi082E2LogY ^ 2)) = q11EdgeEndpointPi082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E2LogY ^ 2) 2 q11EdgeEndpointPi082E2LogP2 q11EdgeEndpointPi082E2LogP3 q11EdgeEndpointPi082E2LogP2_exact hBridge19
theorem q11EdgeEndpointPi082E2LogP4_exact : (q11EdgeEndpointPi082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082E2LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogP4 = N3.frac (743071067330761387710172012052934279425553401221044694172794021046419766549490732566908641) (996622835690404623692423633018100040833495153687268237574524543156270190173883006300586762347286241) := by simp only [q11EdgeEndpointPi082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E2LogP3 = N3.frac (25308870507736938690502355379308831469184345214197532104525397108169) (177377334963170849118420509727367135492204801899303121169733871075074254281) := by simp only [q11EdgeEndpointPi082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge10 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge9.trans hBridge8
  have hInt11 : (177377334963170849118420509727367135492204801899303121169733871075074254281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (996622835690404623692423633018100040833495153687268237574524543156270190173883006300586762347286241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25308870507736938690502355379308831469184345214197532104525397108169 : Int) * (29360103885458028006489 : Int) * (996622835690404623692423633018100040833495153687268237574524543156270190173883006300586762347286241 : Int) = (743071067330761387710172012052934279425553401221044694172794021046419766549490732566908641 : Int) * 177377334963170849118420509727367135492204801899303121169733871075074254281 * 5618659429612780457987161 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2LogP3 * (q11EdgeEndpointPi082E2LogY ^ 2)) = N3.frac (743071067330761387710172012052934279425553401221044694172794021046419766549490732566908641) (996622835690404623692423633018100040833495153687268237574524543156270190173883006300586762347286241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (996622835690404623692423633018100040833495153687268237574524543156270190173883006300586762347286241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (996622835690404623692423633018100040833495153687268237574524543156270190173883006300586762347286241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (743071067330761387710172012052934279425553401221044694172794021046419766549490732566908641 : Int) * 996622835690404623692423633018100040833495153687268237574524543156270190173883006300586762347286241 = (743071067330761387710172012052934279425553401221044694172794021046419766549490732566908641 : Int) * 996622835690404623692423633018100040833495153687268237574524543156270190173883006300586762347286241 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E2LogP3 * (q11EdgeEndpointPi082E2LogY ^ 2)) = q11EdgeEndpointPi082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E2LogY ^ 2) 3 q11EdgeEndpointPi082E2LogP3 q11EdgeEndpointPi082E2LogP4 q11EdgeEndpointPi082E2LogP3_exact hBridge19
theorem q11EdgeEndpointPi082E2LogP5_exact : (q11EdgeEndpointPi082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082E2LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogP5 = N3.frac (21816643731109331358966574677893047874199753551813175981588175278335696273569605857412538419459971679646618171449) (5599684293519320661429462092443715422101670802578222275893317789708474046277431594990573995762809968538630373375301569951801) := by simp only [q11EdgeEndpointPi082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E2LogP4 = N3.frac (743071067330761387710172012052934279425553401221044694172794021046419766549490732566908641) (996622835690404623692423633018100040833495153687268237574524543156270190173883006300586762347286241) := by simp only [q11EdgeEndpointPi082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge10 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge9.trans hBridge8
  have hInt11 : (996622835690404623692423633018100040833495153687268237574524543156270190173883006300586762347286241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5599684293519320661429462092443715422101670802578222275893317789708474046277431594990573995762809968538630373375301569951801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (743071067330761387710172012052934279425553401221044694172794021046419766549490732566908641 : Int) * (29360103885458028006489 : Int) * (5599684293519320661429462092443715422101670802578222275893317789708474046277431594990573995762809968538630373375301569951801 : Int) = (21816643731109331358966574677893047874199753551813175981588175278335696273569605857412538419459971679646618171449 : Int) * 996622835690404623692423633018100040833495153687268237574524543156270190173883006300586762347286241 * 5618659429612780457987161 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2LogP4 * (q11EdgeEndpointPi082E2LogY ^ 2)) = N3.frac (21816643731109331358966574677893047874199753551813175981588175278335696273569605857412538419459971679646618171449) (5599684293519320661429462092443715422101670802578222275893317789708474046277431594990573995762809968538630373375301569951801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5599684293519320661429462092443715422101670802578222275893317789708474046277431594990573995762809968538630373375301569951801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5599684293519320661429462092443715422101670802578222275893317789708474046277431594990573995762809968538630373375301569951801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21816643731109331358966574677893047874199753551813175981588175278335696273569605857412538419459971679646618171449 : Int) * 5599684293519320661429462092443715422101670802578222275893317789708474046277431594990573995762809968538630373375301569951801 = (21816643731109331358966574677893047874199753551813175981588175278335696273569605857412538419459971679646618171449 : Int) * 5599684293519320661429462092443715422101670802578222275893317789708474046277431594990573995762809968538630373375301569951801 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E2LogP4 * (q11EdgeEndpointPi082E2LogY ^ 2)) = q11EdgeEndpointPi082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E2LogY ^ 2) 4 q11EdgeEndpointPi082E2LogP4 q11EdgeEndpointPi082E2LogP5 q11EdgeEndpointPi082E2LogP4_exact hBridge19
theorem q11EdgeEndpointPi082E2LogP6_exact : (q11EdgeEndpointPi082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082E2LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082E2LogP6 = N3.frac (640538926377396608828587604780403491960683275539204529306727759625735400186722219426047497847750596669521023315032318436424347886532561) (31462718958636911733981445204222065465913473063332366395170576672852364699835385486553228376976756771823109670467397515431750590741047157848246826961) := by simp only [q11EdgeEndpointPi082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E2LogP5 = N3.frac (21816643731109331358966574677893047874199753551813175981588175278335696273569605857412538419459971679646618171449) (5599684293519320661429462092443715422101670802578222275893317789708474046277431594990573995762809968538630373375301569951801) := by simp only [q11EdgeEndpointPi082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge10 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge9.trans hBridge8
  have hInt11 : (5599684293519320661429462092443715422101670802578222275893317789708474046277431594990573995762809968538630373375301569951801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (31462718958636911733981445204222065465913473063332366395170576672852364699835385486553228376976756771823109670467397515431750590741047157848246826961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21816643731109331358966574677893047874199753551813175981588175278335696273569605857412538419459971679646618171449 : Int) * (29360103885458028006489 : Int) * (31462718958636911733981445204222065465913473063332366395170576672852364699835385486553228376976756771823109670467397515431750590741047157848246826961 : Int) = (640538926377396608828587604780403491960683275539204529306727759625735400186722219426047497847750596669521023315032318436424347886532561 : Int) * 5599684293519320661429462092443715422101670802578222275893317789708474046277431594990573995762809968538630373375301569951801 * 5618659429612780457987161 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2LogP5 * (q11EdgeEndpointPi082E2LogY ^ 2)) = N3.frac (640538926377396608828587604780403491960683275539204529306727759625735400186722219426047497847750596669521023315032318436424347886532561) (31462718958636911733981445204222065465913473063332366395170576672852364699835385486553228376976756771823109670467397515431750590741047157848246826961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31462718958636911733981445204222065465913473063332366395170576672852364699835385486553228376976756771823109670467397515431750590741047157848246826961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (31462718958636911733981445204222065465913473063332366395170576672852364699835385486553228376976756771823109670467397515431750590741047157848246826961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (640538926377396608828587604780403491960683275539204529306727759625735400186722219426047497847750596669521023315032318436424347886532561 : Int) * 31462718958636911733981445204222065465913473063332366395170576672852364699835385486553228376976756771823109670467397515431750590741047157848246826961 = (640538926377396608828587604780403491960683275539204529306727759625735400186722219426047497847750596669521023315032318436424347886532561 : Int) * 31462718958636911733981445204222065465913473063332366395170576672852364699835385486553228376976756771823109670467397515431750590741047157848246826961 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E2LogP5 * (q11EdgeEndpointPi082E2LogY ^ 2)) = q11EdgeEndpointPi082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E2LogY ^ 2) 5 q11EdgeEndpointPi082E2LogP5 q11EdgeEndpointPi082E2LogP6 q11EdgeEndpointPi082E2LogP5_exact hBridge19
def q11EdgeEndpointPi082E2LogPositive : QI := ⟨((841743068515 : Rat) / 549755813888), ((210435767129 : Rat) / 137438953472)⟩
theorem q11EdgeEndpointPi082E2LogPositive_exact : logPos q11EdgeEndpointPi082E2LogArgument q11EdgeEndpointPi082E2LogK = q11EdgeEndpointPi082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082E2LogArgument q11EdgeEndpointPi082E2LogK q11EdgeEndpointPi082E2LogDown q11EdgeEndpointPi082E2LogUp q11EdgeEndpointPi082E2LogY q11EdgeEndpointPi082E2LogH0 q11EdgeEndpointPi082E2LogP6 q11EdgeEndpointPi082E2LogPositive
    q11EdgeEndpointPi082E2LogDown_exact q11EdgeEndpointPi082E2LogUp_exact q11EdgeEndpointPi082E2LogY_exact q11EdgeEndpointPi082E2LogH0_exact q11EdgeEndpointPi082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E2LogDown = N3.frac (1270859530843) (1099511627776) := by simp only [q11EdgeEndpointPi082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082E2LogUp = N3.frac (317714882711) (274877906944) := by simp only [q11EdgeEndpointPi082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082E2LogY = N3.frac (171347903067) (2370371158619) := by simp only [q11EdgeEndpointPi082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082E2LogH0 = N3.frac (196331402348625093047881782244965601008209221159526018430778255974433751835192957041344296806113729936373428680994512769610372) (195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035) := by simp only [q11EdgeEndpointPi082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082E2LogP6 = N3.frac (640538926377396608828587604780403491960683275539204529306727759625735400186722219426047497847750596669521023315032318436424347886532561) (31462718958636911733981445204222065465913473063332366395170576672852364699835385486553228376976756771823109670467397515431750590741047157848246826961) := by simp only [q11EdgeEndpointPi082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1270859530843 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2370371158619 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2370371158619 ≤ (171347903067 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpointPi082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (171347903067 : Int) * (196331402348625093047881782244965601008209221159526018430778255974433751835192957041344296806113729936373428680994512769610372 : Int) * (464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665 : Int) = (33640974098640388584292303213785567450304031098498029549741448054078588139669776162361357680507253090115530335145485439206091724813810924 : Int) * 2370371158619 * 195988950273176223150031173235530039773558478090237779656266122639796591619710105824670089851698348898852063068135554948313035 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogH0) = N3.frac (33640974098640388584292303213785567450304031098498029549741448054078588139669776162361357680507253090115530335145485439206091724813810924) (464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (33640974098640388584292303213785567450304031098498029549741448054078588139669776162361357680507253090115530335145485439206091724813810924 : Int) * (464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665 : Int) = (67281948197280777168584606427571134900608062196996059099482896108157176279339552324722715361014506180231060670290970878412183449627621848 : Int) * 1 * 464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogH0)) = N3.frac (67281948197280777168584606427571134900608062196996059099482896108157176279339552324722715361014506180231060670290970878412183449627621848) (464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (31462718958636911733981445204222065465913473063332366395170576672852364699835385486553228376976756771823109670467397515431750590741047157848246826961 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (74578321591288153603817634582579918389002587196333388497203500234167433837082738854335672992749303853659298682505308335919600579794293645350065810201435976726859 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (171347903067 : Int) * (640538926377396608828587604780403491960683275539204529306727759625735400186722219426047497847750596669521023315032318436424347886532561 : Int) * (74578321591288153603817634582579918389002587196333388497203500234167433837082738854335672992749303853659298682505308335919600579794293645350065810201435976726859 : Int) = (109755001867554403589375345322430283361627471672179669845936548867308585549784932554669491036154260362120501336302804703416716163740267576967264587 : Int) * 2370371158619 * 31462718958636911733981445204222065465913473063332366395170576672852364699835385486553228376976756771823109670467397515431750590741047157848246826961 := by decide +kernel
  have hBridge31 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogP6) = N3.frac (109755001867554403589375345322430283361627471672179669845936548867308585549784932554669491036154260362120501336302804703416716163740267576967264587) (74578321591288153603817634582579918389002587196333388497203500234167433837082738854335672992749303853659298682505308335919600579794293645350065810201435976726859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2370371158619 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (171347903067 : Int) * (171347903067 : Int) * (5618659429612780457987161 : Int) = (29360103885458028006489 : Int) * 2370371158619 * 2370371158619 := by decide +kernel
  have hBridge36 : (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) = N3.frac (29360103885458028006489) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpointPi082E2LogY ^ 2) = (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogY) := pow_two q11EdgeEndpointPi082E2LogY
  have hBridge38 : (q11EdgeEndpointPi082E2LogY ^ 2) = N3.frac (29360103885458028006489) (5618659429612780457987161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5618659429612780457987161 - (29360103885458028006489 : Int) * 1) * (5618659429612780457987161 : Int) = (5589299325727322429980672 : Int) * 1 * 5618659429612780457987161 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpointPi082E2LogY ^ 2)) = N3.frac (5589299325727322429980672) (5618659429612780457987161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (74578321591288153603817634582579918389002587196333388497203500234167433837082738854335672992749303853659298682505308335919600579794293645350065810201435976726859 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5618659429612780457987161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (74188615239274178701642433384767237141862536639865929755773649164283450634724071253237109504772952286651649524432054877661048736112779870878775156977118759354368 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5589299325727322429980672 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (109755001867554403589375345322430283361627471672179669845936548867308585549784932554669491036154260362120501336302804703416716163740267576967264587 : Int) * 5618659429612780457987161 * (74188615239274178701642433384767237141862536639865929755773649164283450634724071253237109504772952286651649524432054877661048736112779870878775156977118759354368 : Int) = (109755001867554403589375345322430283361627471672179669845936548867308585549784932554669491036154260362120501336302804703416716163740267576967264587 : Int) * 74578321591288153603817634582579918389002587196333388497203500234167433837082738854335672992749303853659298682505308335919600579794293645350065810201435976726859 * (5589299325727322429980672 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E2LogY ^ 2))) = N3.frac (109755001867554403589375345322430283361627471672179669845936548867308585549784932554669491036154260362120501336302804703416716163740267576967264587) (74188615239274178701642433384767237141862536639865929755773649164283450634724071253237109504772952286651649524432054877661048736112779870878775156977118759354368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (74188615239274178701642433384767237141862536639865929755773649164283450634724071253237109504772952286651649524432054877661048736112779870878775156977118759354368 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (37094307619637089350821216692383618570931268319932964877886824582141725317362035626618554752386476143325824762216027438830524368056389935439387578488559379677184 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (109755001867554403589375345322430283361627471672179669845936548867308585549784932554669491036154260362120501336302804703416716163740267576967264587 : Int) * (37094307619637089350821216692383618570931268319932964877886824582141725317362035626618554752386476143325824762216027438830524368056389935439387578488559379677184 : Int) = (109755001867554403589375345322430283361627471672179669845936548867308585549784932554669491036154260362120501336302804703416716163740267576967264587 : Int) * 1 * 74188615239274178701642433384767237141862536639865929755773649164283450634724071253237109504772952286651649524432054877661048736112779870878775156977118759354368 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E2LogY ^ 2)))) = N3.frac (109755001867554403589375345322430283361627471672179669845936548867308585549784932554669491036154260362120501336302804703416716163740267576967264587) (37094307619637089350821216692383618570931268319932964877886824582141725317362035626618554752386476143325824762216027438830524368056389935439387578488559379677184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeEndpointPi082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeEndpointPi082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeEndpointPi082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeEndpointPi082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((317714882711 : Int) * 1099511627776 - (1270859530843 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeEndpointPi082E2LogUp - q11EdgeEndpointPi082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1270859530843 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1270859530843 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1270859530843 : Int) = (1 : Int) * 1099511627776 * (1270859530843 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpointPi082E2LogUp - q11EdgeEndpointPi082E2LogDown) / q11EdgeEndpointPi082E2LogDown) = N3.frac (1) (1270859530843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (37094307619637089350821216692383618570931268319932964877886824582141725317362035626618554752386476143325824762216027438830524368056389935439387578488559379677184 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((67281948197280777168584606427571134900608062196996059099482896108157176279339552324722715361014506180231060670290970878412183449627621848 : Int) * 37094307619637089350821216692383618570931268319932964877886824582141725317362035626618554752386476143325824762216027438830524368056389935439387578488559379677184 - (109755001867554403589375345322430283361627471672179669845936548867308585549784932554669491036154260362120501336302804703416716163740267576967264587 : Int) * 464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665) * (185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920 : Int) = (26861353406619600133599612275039227297261447683437767543481011876285342051724676750773964923072077384945744443430286234425163188297228503521513186940261446885769 : Int) * 464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665 * 37094307619637089350821216692383618570931268319932964877886824582141725317362035626618554752386476143325824762216027438830524368056389935439387578488559379677184 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E2LogY ^ 2))))) = N3.frac (26861353406619600133599612275039227297261447683437767543481011876285342051724676750773964923072077384945744443430286234425163188297228503521513186940261446885769) (185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpointPi082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (17687944230860275912676437708083924565759309921232683600371753970213759096795099080380704284852254935896789914234174460807096656826205222816175259823112192000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((26861353406619600133599612275039227297261447683437767543481011876285342051724676750773964923072077384945744443430286234425163188297228503521513186940261446885769 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920) * (17687944230860275912676437708083924565759309921232683600371753970213759096795099080380704284852254935896789914234174460807096656826205222816175259823112192000000000000000000000 : Int) = (27082395631825165441490925792497079147556241975870957898845206998006135064116971801857078758006473607670351889312845591923037259389697669008291752771389267406586699475324989753 : Int) * 185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E2LogY ^ 2))))) + ((q11EdgeEndpointPi082E2LogK : Rat) * L2.lo)) = N3.frac (27082395631825165441490925792497079147556241975870957898845206998006135064116971801857078758006473607670351889312845591923037259389697669008291752771389267406586699475324989753) (17687944230860275912676437708083924565759309921232683600371753970213759096795099080380704284852254935896789914234174460807096656826205222816175259823112192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (37094307619637089350821216692383618570931268319932964877886824582141725317362035626618554752386476143325824762216027438830524368056389935439387578488559379677184 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((67281948197280777168584606427571134900608062196996059099482896108157176279339552324722715361014506180231060670290970878412183449627621848 : Int) * 37094307619637089350821216692383618570931268319932964877886824582141725317362035626618554752386476143325824762216027438830524368056389935439387578488559379677184 + (109755001867554403589375345322430283361627471672179669845936548867308585549784932554669491036154260362120501336302804703416716163740267576967264587 : Int) * 464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665) * (185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920 : Int) = (26861353406620697683618287819075121050714671986271383818197733672983801417213349836629462772397624079856105986033907439438526216344262670683150589616031119531639 : Int) * 464566555135550300625301881968271243354628962111307252197029556685093393676099429380526341355205049164261267573894935322981307432450298665 * 37094307619637089350821216692383618570931268319932964877886824582141725317362035626618554752386476143325824762216027438830524368056389935439387578488559379677184 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E2LogY ^ 2))))) = N3.frac (26861353406620697683618287819075121050714671986271383818197733672983801417213349836629462772397624079856105986033907439438526216344262670683150589616031119531639) (185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1270859530843 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((26861353406620697683618287819075121050714671986271383818197733672983801417213349836629462772397624079856105986033907439438526216344262670683150589616031119531639 : Int) * 1270859530843 + (1 : Int) * 185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920) * (185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920 : Int) = (26861353406766639491974681465751135857255909168432966536185024206286209908682724322319574791856083301827279508724436300785589732544655075722086051058708693737079 : Int) * 185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920 * 1270859530843 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E2LogY ^ 2))))) + ((q11EdgeEndpointPi082E2LogUp - q11EdgeEndpointPi082E2LogDown) / q11EdgeEndpointPi082E2LogDown)) = N3.frac (26861353406766639491974681465751135857255909168432966536185024206286209908682724322319574791856083301827279508724436300785589732544655075722086051058708693737079) (185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpointPi082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (17687944230860275912676437708083924565759309921232683600371753970213759096795099080380704284852254935896789914234174460807096656826205222816175259823112192000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((26861353406766639491974681465751135857255909168432966536185024206286209908682724322319574791856083301827279508724436300785589732544655075722086051058708693737079 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920) * (17687944230860275912676437708083924565759309921232683600371753970213759096795099080380704284852254935896789914234174460807096656826205222816175259823112192000000000000000000000 : Int) = (27082395631839188207484617453083272180154992438586014812069744371854115325513085752335349014235647866202658618898303854156169125069399173390318244680322062569331591193701682887 : Int) * 185471538098185446754106083461918092854656341599664824389434122910708626586810178133092773761932380716629123811080137194152621840281949677196937892442796898385920 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E2LogY ^ 2))))) + ((q11EdgeEndpointPi082E2LogUp - q11EdgeEndpointPi082E2LogDown) / q11EdgeEndpointPi082E2LogDown)) + ((q11EdgeEndpointPi082E2LogK : Rat) * L2.hi)) = N3.frac (27082395631839188207484617453083272180154992438586014812069744371854115325513085752335349014235647866202658618898303854156169125069399173390318244680322062569331591193701682887) (17687944230860275912676437708083924565759309921232683600371753970213759096795099080380704284852254935896789914234174460807096656826205222816175259823112192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (17687944230860275912676437708083924565759309921232683600371753970213759096795099080380704284852254935896789914234174460807096656826205222816175259823112192000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1683486137030 : Int) * 17687944230860275912676437708083924565759309921232683600371753970213759096795099080380704284852254935896789914234174460807096656826205222816175259823112192000000000000000000000 ≤ (27082395631825165441490925792497079147556241975870957898845206998006135064116971801857078758006473607670351889312845591923037259389697669008291752771389267406586699475324989753 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (27082395631825165441490925792497079147556241975870957898845206998006135064116971801857078758006473607670351889312845591923037259389697669008291752771389267406586699475324989753 : Int) * 1099511627776 < ((1683486137030 : Int)+1) * 17687944230860275912676437708083924565759309921232683600371753970213759096795099080380704284852254935896789914234174460807096656826205222816175259823112192000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E2LogY ^ 2))))) + ((q11EdgeEndpointPi082E2LogK : Rat) * L2.lo))) = N3.frac (1683486137030) 1099511627776 := root129_rdn_cert (1683486137030 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (17687944230860275912676437708083924565759309921232683600371753970213759096795099080380704284852254935896789914234174460807096656826205222816175259823112192000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1683486137032 : Int)-1) * 17687944230860275912676437708083924565759309921232683600371753970213759096795099080380704284852254935896789914234174460807096656826205222816175259823112192000000000000000000000 < (27082395631839188207484617453083272180154992438586014812069744371854115325513085752335349014235647866202658618898303854156169125069399173390318244680322062569331591193701682887 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (27082395631839188207484617453083272180154992438586014812069744371854115325513085752335349014235647866202658618898303854156169125069399173390318244680322062569331591193701682887 : Int) * 1099511627776 ≤ (1683486137032 : Int) * 17687944230860275912676437708083924565759309921232683600371753970213759096795099080380704284852254935896789914234174460807096656826205222816175259823112192000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E2LogY ^ 2))))) + ((q11EdgeEndpointPi082E2LogUp - q11EdgeEndpointPi082E2LogDown) / q11EdgeEndpointPi082E2LogDown)) + ((q11EdgeEndpointPi082E2LogK : Rat) * L2.hi))) = N3.frac (1683486137032) 1099511627776 := root129_rup_cert (1683486137032 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpointPi082E2LogPositive.lo = N3.frac (841743068515) (549755813888) := by simp only [q11EdgeEndpointPi082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpointPi082E2LogPositive.hi = N3.frac (210435767129) (137438953472) := by simp only [q11EdgeEndpointPi082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1683486137030 : Int) * 549755813888 = (841743068515 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E2LogY ^ 2))))) + ((q11EdgeEndpointPi082E2LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1683486137032 : Int) * 137438953472 = (210435767129 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082E2LogY * q11EdgeEndpointPi082E2LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082E2LogY ^ 2))))) + ((q11EdgeEndpointPi082E2LogUp - q11EdgeEndpointPi082E2LogDown) / q11EdgeEndpointPi082E2LogDown)) + ((q11EdgeEndpointPi082E2LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpointPi082E2LogValue : QI := ⟨((841743068515 : Rat) / 549755813888), ((210435767129 : Rat) / 137438953472)⟩
theorem q11EdgeEndpointPi082E2LogValue_exact : logI q11EdgeEndpointPi082E2LogArgument = q11EdgeEndpointPi082E2LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082E2LogArgument q11EdgeEndpointPi082E2LogK q11EdgeEndpointPi082E2LogPositive q11EdgeEndpointPi082E2LogValue q11EdgeEndpointPi082E2LogK_exact q11EdgeEndpointPi082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E2LogArgument = N3.frac (115584001) (25000000) := by simp only [q11EdgeEndpointPi082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (115584001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082E2LogPositive.lo = N3.frac (841743068515) (549755813888) := by simp only [q11EdgeEndpointPi082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082E2LogPositive.hi = N3.frac (210435767129) (137438953472) := by simp only [q11EdgeEndpointPi082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082E2LogValue.lo = N3.frac (841743068515) (549755813888) := by simp only [q11EdgeEndpointPi082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082E2LogValue.hi = N3.frac (210435767129) (137438953472) := by simp only [q11EdgeEndpointPi082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (841743068515 : Int) * 549755813888 = (841743068515 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082E2LogPositive.lo = q11EdgeEndpointPi082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (210435767129 : Int) * 137438953472 = (210435767129 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082E2LogPositive.hi = q11EdgeEndpointPi082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082E2AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082E2AtanArgument = q11EdgeEndpointPi082E2AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082E2AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082E2AtanArgument = q11EdgeEndpointPi082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082E2AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082E2AtanMagnitude = q11EdgeEndpointPi082E2AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082E2AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082E2AtanMagnitude = q11EdgeEndpointPi082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082E2AtanIndex_exact : atIdx q11EdgeEndpointPi082E2AtanReduced = q11EdgeEndpointPi082E2AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082E2AtanIndex]
theorem q11EdgeEndpointPi082E2AtanRatio_exact : (q11EdgeEndpointPi082E2AtanReduced - (q11EdgeEndpointPi082E2AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082E2AtanReduced * ((q11EdgeEndpointPi082E2AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082E2AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082E2AtanReduced - ((q11EdgeEndpointPi082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082E2AtanReduced * ((q11EdgeEndpointPi082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082E2AtanReduced * ((q11EdgeEndpointPi082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082E2AtanReduced - ((q11EdgeEndpointPi082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082E2AtanReduced * ((q11EdgeEndpointPi082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082E2AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082E2AtanReduced - ((q11EdgeEndpointPi082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082E2AtanReduced * ((q11EdgeEndpointPi082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082E2AtanDown_exact : rdn q11EdgeEndpointPi082E2AtanRatio = q11EdgeEndpointPi082E2AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082E2AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082E2AtanRatio) = q11EdgeEndpointPi082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082E2AtanUp_exact : rup q11EdgeEndpointPi082E2AtanRatio = q11EdgeEndpointPi082E2AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082E2AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082E2AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082E2AtanRatio) = q11EdgeEndpointPi082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082E2AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082E2AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082E2AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082E2AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082E2AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082E2AtanH6_exact : hsum (-q11EdgeEndpointPi082E2AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082E2AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082E2AtanH5_exact : hsum (-q11EdgeEndpointPi082E2AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082E2AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH6)) = q11EdgeEndpointPi082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082E2AtanDown ^ 2) 5 0 q11EdgeEndpointPi082E2AtanH6 q11EdgeEndpointPi082E2AtanH5 q11EdgeEndpointPi082E2AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082E2AtanH4_exact : hsum (-q11EdgeEndpointPi082E2AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082E2AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E2AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH5)) = q11EdgeEndpointPi082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082E2AtanDown ^ 2) 4 1 q11EdgeEndpointPi082E2AtanH5 q11EdgeEndpointPi082E2AtanH4 q11EdgeEndpointPi082E2AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082E2AtanH3_exact : hsum (-q11EdgeEndpointPi082E2AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082E2AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E2AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082E2AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH4)) = q11EdgeEndpointPi082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082E2AtanDown ^ 2) 3 2 q11EdgeEndpointPi082E2AtanH4 q11EdgeEndpointPi082E2AtanH3 q11EdgeEndpointPi082E2AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082E2AtanH2_exact : hsum (-q11EdgeEndpointPi082E2AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082E2AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E2AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082E2AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH3)) = q11EdgeEndpointPi082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082E2AtanDown ^ 2) 2 3 q11EdgeEndpointPi082E2AtanH3 q11EdgeEndpointPi082E2AtanH2 q11EdgeEndpointPi082E2AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082E2AtanH1_exact : hsum (-q11EdgeEndpointPi082E2AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082E2AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E2AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082E2AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH2)) = q11EdgeEndpointPi082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082E2AtanDown ^ 2) 1 4 q11EdgeEndpointPi082E2AtanH2 q11EdgeEndpointPi082E2AtanH1 q11EdgeEndpointPi082E2AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082E2AtanH0_exact : hsum (-q11EdgeEndpointPi082E2AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082E2AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082E2AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082E2AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082E2AtanDown ^ 2)) * q11EdgeEndpointPi082E2AtanH1)) = q11EdgeEndpointPi082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082E2AtanDown ^ 2) 0 5 q11EdgeEndpointPi082E2AtanH1 q11EdgeEndpointPi082E2AtanH0 q11EdgeEndpointPi082E2AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082E2AtanP0_exact : (q11EdgeEndpointPi082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082E2AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082E2AtanP1_exact : (q11EdgeEndpointPi082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082E2AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge10 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2AtanP0 * (q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E2AtanP0 * (q11EdgeEndpointPi082E2AtanDown ^ 2)) = q11EdgeEndpointPi082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E2AtanDown ^ 2) 0 q11EdgeEndpointPi082E2AtanP0 q11EdgeEndpointPi082E2AtanP1 q11EdgeEndpointPi082E2AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082E2AtanP2_exact : (q11EdgeEndpointPi082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082E2AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E2AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge10 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2AtanP1 * (q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E2AtanP1 * (q11EdgeEndpointPi082E2AtanDown ^ 2)) = q11EdgeEndpointPi082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E2AtanDown ^ 2) 1 q11EdgeEndpointPi082E2AtanP1 q11EdgeEndpointPi082E2AtanP2 q11EdgeEndpointPi082E2AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082E2AtanP3_exact : (q11EdgeEndpointPi082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082E2AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E2AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge10 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2AtanP2 * (q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E2AtanP2 * (q11EdgeEndpointPi082E2AtanDown ^ 2)) = q11EdgeEndpointPi082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E2AtanDown ^ 2) 2 q11EdgeEndpointPi082E2AtanP2 q11EdgeEndpointPi082E2AtanP3 q11EdgeEndpointPi082E2AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082E2AtanP4_exact : (q11EdgeEndpointPi082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082E2AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E2AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge10 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2AtanP3 * (q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E2AtanP3 * (q11EdgeEndpointPi082E2AtanDown ^ 2)) = q11EdgeEndpointPi082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E2AtanDown ^ 2) 3 q11EdgeEndpointPi082E2AtanP3 q11EdgeEndpointPi082E2AtanP4 q11EdgeEndpointPi082E2AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082E2AtanP5_exact : (q11EdgeEndpointPi082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082E2AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E2AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge10 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2AtanP4 * (q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E2AtanP4 * (q11EdgeEndpointPi082E2AtanDown ^ 2)) = q11EdgeEndpointPi082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E2AtanDown ^ 2) 4 q11EdgeEndpointPi082E2AtanP4 q11EdgeEndpointPi082E2AtanP5 q11EdgeEndpointPi082E2AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082E2AtanP6_exact : (q11EdgeEndpointPi082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082E2AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082E2AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082E2AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanDown) := pow_two q11EdgeEndpointPi082E2AtanDown
  have hBridge10 : (q11EdgeEndpointPi082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082E2AtanP5 * (q11EdgeEndpointPi082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082E2AtanP5 * (q11EdgeEndpointPi082E2AtanDown ^ 2)) = q11EdgeEndpointPi082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082E2AtanDown ^ 2) 5 q11EdgeEndpointPi082E2AtanP5 q11EdgeEndpointPi082E2AtanP6 q11EdgeEndpointPi082E2AtanP5_exact hBridge19
def q11EdgeEndpointPi082E2AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082E2AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082E2AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082E2AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082E2AtanSeries_exact : atser q11EdgeEndpointPi082E2AtanRatio = q11EdgeEndpointPi082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082E2AtanRatio q11EdgeEndpointPi082E2AtanDown q11EdgeEndpointPi082E2AtanUp q11EdgeEndpointPi082E2AtanH0 q11EdgeEndpointPi082E2AtanP6 q11EdgeEndpointPi082E2AtanSeries
    q11EdgeEndpointPi082E2AtanDown_exact q11EdgeEndpointPi082E2AtanUp_exact q11EdgeEndpointPi082E2AtanH0_exact q11EdgeEndpointPi082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082E2AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082E2AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082E2AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanH0) - ((q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanH0) + ((q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082E2AtanUp - q11EdgeEndpointPi082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanH0) + ((q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082E2AtanUp - q11EdgeEndpointPi082E2AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082E2AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082E2AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanH0) - ((q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanH0) + ((q11EdgeEndpointPi082E2AtanDown * q11EdgeEndpointPi082E2AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082E2AtanUp - q11EdgeEndpointPi082E2AtanDown)) = q11EdgeEndpointPi082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082E2AtanShifted_exact : atanS q11EdgeEndpointPi082E2AtanReduced = q11EdgeEndpointPi082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082E2AtanReduced q11EdgeEndpointPi082E2AtanRatio q11EdgeEndpointPi082E2AtanIndex q11EdgeEndpointPi082E2AtanSeries q11EdgeEndpointPi082E2AtanShifted
    q11EdgeEndpointPi082E2AtanIndex_exact q11EdgeEndpointPi082E2AtanRatio_exact q11EdgeEndpointPi082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E2AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082E2AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082E2AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082E2AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082E2AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082E2AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082E2AtanSeries.lo) = q11EdgeEndpointPi082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082E2AtanSeries.hi) = q11EdgeEndpointPi082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082E2AtanPositive_exact : atanP q11EdgeEndpointPi082E2AtanMagnitude = q11EdgeEndpointPi082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082E2AtanMagnitude q11EdgeEndpointPi082E2AtanReduced q11EdgeEndpointPi082E2AtanShifted q11EdgeEndpointPi082E2AtanPositive
    q11EdgeEndpointPi082E2AtanReduced_exact q11EdgeEndpointPi082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E2AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082E2AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082E2AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082E2AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082E2AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082E2AtanShifted.lo = q11EdgeEndpointPi082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082E2AtanShifted.hi = q11EdgeEndpointPi082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082E2AtanValue_exact : atanI q11EdgeEndpointPi082E2AtanArgument = q11EdgeEndpointPi082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082E2AtanArgument q11EdgeEndpointPi082E2AtanMagnitude q11EdgeEndpointPi082E2AtanPositive q11EdgeEndpointPi082E2AtanValue
    q11EdgeEndpointPi082E2AtanMagnitude_exact q11EdgeEndpointPi082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E2AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082E2AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082E2AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082E2AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082E2AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082E2AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082E2AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082E2AtanPositive.lo) = q11EdgeEndpointPi082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082E2AtanPositive.hi) = q11EdgeEndpointPi082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082E2 : EV := ⟨⟨((69281744515 : Rat) / 137438953472), ((138563489031 : Rat) / 274877906944)⟩, ⟨((841743068515 : Rat) / 1099511627776), ((210435767129 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082E2AtU_exact : edge q11EdgeEndpointPi082E2U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082E2 := by
  refine q11Edge082_exact q11EdgeEndpointPi082E2U q11EdgeEndpointPi082Y q11EdgeEndpointPi082E2LogArgument q11EdgeEndpointPi082E2AtanArgument q11EdgeEndpointPi082E2LogValue q11EdgeEndpointPi082E2AtanValue q11EdgeEndpointPi082E2
    q11EdgeEndpointPi082E2LogArgument_exact q11EdgeEndpointPi082E2AtanArgument_exact q11EdgeEndpointPi082E2LogValue_exact q11EdgeEndpointPi082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082E2U = N3.frac (-10751) (5000) := by simp only [q11EdgeEndpointPi082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-10751 : Int) * 1 < (0 : Int) * 5000 := by decide +kernel
  have hBridge19 : q11EdgeEndpointPi082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082E2LogValue.lo = N3.frac (841743068515) (549755813888) := by simp only [q11EdgeEndpointPi082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082E2LogValue.hi = N3.frac (210435767129) (137438953472) := by simp only [q11EdgeEndpointPi082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (841743068515 : Int) * (1099511627776 : Int) = (841743068515 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.lo) = N3.frac (841743068515) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (210435767129 : Int) * (274877906944 : Int) = (210435767129 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.hi) = N3.frac (210435767129) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082E2AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082E2AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((210435767129 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64442139815 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.hi) - (1 : Rat)) = N3.frac (-64442139815) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (274877906944000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-10751 : Int) * (-64442139815 : Int) * (274877906944000 : Int) = (138563489030213 : Int) * 5000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.hi) - (1 : Rat))) = N3.frac (138563489030213) (274877906944000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E2AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (274877906944000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (274877906944000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((138563489030213 : Int) * 1 + (0 : Int) * 274877906944000) * (274877906944000 : Int) = (138563489030213 : Int) * 274877906944000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E2AtanValue.lo)) = N3.frac (138563489030213) (274877906944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((841743068515 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-257768559261 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.lo) - (1 : Rat)) = N3.frac (-257768559261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-10751 : Int) * (-257768559261 : Int) * (5497558138880000 : Int) = (2771269780615011 : Int) * 5000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.lo) - (1 : Rat))) = N3.frac (2771269780615011) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E2AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2771269780615011 : Int) * 1 + (0 : Int) * 5497558138880000) * (5497558138880000 : Int) = (2771269780615011 : Int) * 5497558138880000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E2AtanValue.hi)) = N3.frac (2771269780615011) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (274877906944000 : Nat) := by decide +kernel
  have hInt79 : (554253956120 : Int) * 274877906944000 ≤ (138563489030213 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (138563489030213 : Int) * 1099511627776 < ((554253956120 : Int)+1) * 274877906944000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E2AtanValue.lo))) = N3.frac (554253956120) 1099511627776 := root129_rdn_cert (554253956120 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497558138880000 : Nat) := by decide +kernel
  have hInt83 : ((554253956124 : Int)-1) * 5497558138880000 < (2771269780615011 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2771269780615011 : Int) * 1099511627776 ≤ (554253956124 : Int) * 5497558138880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E2AtanValue.hi))) = N3.frac (554253956124) 1099511627776 := root129_rup_cert (554253956124 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082E2.g.lo = N3.frac (69281744515) (137438953472) := by simp only [q11EdgeEndpointPi082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (554253956120 : Int) * 137438953472 = (69281744515 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E2AtanValue.lo))) = q11EdgeEndpointPi082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082E2.g.hi = N3.frac (138563489031) (274877906944) := by simp only [q11EdgeEndpointPi082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (554253956124 : Int) * 274877906944 = (138563489031 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082E2AtanValue.hi))) = q11EdgeEndpointPi082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082E2.l.lo = N3.frac (841743068515) (1099511627776) := by simp only [q11EdgeEndpointPi082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (841743068515 : Int) * 1099511627776 = (841743068515 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.lo) = q11EdgeEndpointPi082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082E2.l.hi = N3.frac (210435767129) (274877906944) := by simp only [q11EdgeEndpointPi082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (210435767129 : Int) * 274877906944 = (210435767129 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082E2LogValue.hi) = q11EdgeEndpointPi082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082E2.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082E2AtanValue.lo = q11EdgeEndpointPi082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082E2.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082E2AtanValue.hi = q11EdgeEndpointPi082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082E2_exact : edge (q11EdgeEndpointPi082X - 2) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082E2 := by
  rw [q11EdgeEndpointPi082E2U_exact]
  exact q11EdgeEndpointPi082E2AtU_exact

end Li2Lean.P0.Q11Data
end
