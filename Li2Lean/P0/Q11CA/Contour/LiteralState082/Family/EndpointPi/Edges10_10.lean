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

def q11EdgeEndpointPi082F01U : Rat := ((6749 : Rat) / 5000)
def q11EdgeEndpointPi082F01LogArgument : Rat := ((45549001 : Rat) / 25000000)
def q11EdgeEndpointPi082F01AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082F01U_exact : q11EdgeEndpointPi082X + frequencyEdge 1 = q11EdgeEndpointPi082F01U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 2 + (3 : Int) * 5000) * (5000 : Int) = (6749 : Int) * 5000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X + frequencyEdge 1) = N3.frac (6749) (5000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082F01U = N3.frac (6749) (5000) := by simp only [q11EdgeEndpointPi082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6749 : Int) * 5000 = (6749 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X + frequencyEdge 1) = q11EdgeEndpointPi082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082F01LogArgument_exact : q11EdgeEndpointPi082F01U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082F01LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082F01U = N3.frac (6749) (5000) := by simp only [q11EdgeEndpointPi082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6749 : Int) * (6749 : Int) * (25000000 : Int) = (45549001 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01U * q11EdgeEndpointPi082F01U) = N3.frac (45549001) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01U ^ 2) = (q11EdgeEndpointPi082F01U * q11EdgeEndpointPi082F01U) := pow_two q11EdgeEndpointPi082F01U
  have hBridge8 : (q11EdgeEndpointPi082F01U ^ 2) = N3.frac (45549001) (25000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((45549001 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (45549001 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082F01U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (45549001) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082F01LogArgument = N3.frac (45549001) (25000000) := by simp only [q11EdgeEndpointPi082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45549001 : Int) * 25000000 = (45549001 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082F01U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082F01AtanArgument_exact : q11EdgeEndpointPi082F01U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F01AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082F01U = N3.frac (6749) (5000) := by simp only [q11EdgeEndpointPi082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082F01U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082F01U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082F01AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082F01U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082F01AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082F01LogK : Int := 1
def q11EdgeEndpointPi082F01LogDown : Rat := ((1001633124661 : Rat) / 1099511627776)
def q11EdgeEndpointPi082F01LogUp : Rat := ((500816562331 : Rat) / 549755813888)
def q11EdgeEndpointPi082F01LogY : Rat := ((-97878503115 : Rat) / 2101144752437)
theorem q11EdgeEndpointPi082F01LogK_exact : logRed q11EdgeEndpointPi082F01LogArgument = q11EdgeEndpointPi082F01LogK := by
  have hBridge1 : q11EdgeEndpointPi082F01LogArgument = N3.frac (45549001) (25000000) := by simp only [q11EdgeEndpointPi082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (5451001 : Int) * 45549001 + (-9931506 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082F01LogArgument.num = (45549001 : Int) ∧ q11EdgeEndpointPi082F01LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (5451001) (-9931506) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 25 ≤ 45549001 := by decide +kernel
  have hInt6 : (45549001 : Nat) < 2 ^ (25 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 45549001 = 25 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 24 ≤ 25000000 := by decide +kernel
  have hInt9 : (25000000 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 25000000 = 24 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45549001 : Int) * 1 * (50000000 : Int) = (45549001 : Int) * 25000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F01LogArgument / pow2z (1 : Int)) = N3.frac (45549001) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (45549001 : Int) * 3 ≤ (4 : Int) * 50000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpointPi082F01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (50000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 50000000 ≤ (45549001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (25 : Int) - 24 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 45549001 : Int) - (Nat.log2 25000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpointPi082F01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeEndpointPi082F01LogDown_exact : rdn (q11EdgeEndpointPi082F01LogArgument / pow2z q11EdgeEndpointPi082F01LogK) = q11EdgeEndpointPi082F01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpointPi082F01LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F01LogArgument = N3.frac (45549001) (25000000) := by simp only [q11EdgeEndpointPi082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45549001 : Int) * 1 * (50000000 : Int) = (45549001 : Int) * 25000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01LogArgument / pow2z q11EdgeEndpointPi082F01LogK) = N3.frac (45549001) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000000 : Nat) := by decide +kernel
  have hInt17 : (1001633124661 : Int) * 50000000 ≤ (45549001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (45549001 : Int) * 1099511627776 < ((1001633124661 : Int)+1) * 50000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpointPi082F01LogArgument / pow2z q11EdgeEndpointPi082F01LogK)) = N3.frac (1001633124661) 1099511627776 := root129_rdn_cert (1001633124661 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082F01LogDown = N3.frac (1001633124661) (1099511627776) := by simp only [q11EdgeEndpointPi082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1001633124661 : Int) * 1099511627776 = (1001633124661 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpointPi082F01LogArgument / pow2z q11EdgeEndpointPi082F01LogK)) = q11EdgeEndpointPi082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082F01LogUp_exact : rup (q11EdgeEndpointPi082F01LogArgument / pow2z q11EdgeEndpointPi082F01LogK) = q11EdgeEndpointPi082F01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpointPi082F01LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F01LogArgument = N3.frac (45549001) (25000000) := by simp only [q11EdgeEndpointPi082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45549001 : Int) * 1 * (50000000 : Int) = (45549001 : Int) * 25000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01LogArgument / pow2z q11EdgeEndpointPi082F01LogK) = N3.frac (45549001) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000000 : Nat) := by decide +kernel
  have hInt17 : ((1001633124662 : Int)-1) * 50000000 < (45549001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (45549001 : Int) * 1099511627776 ≤ (1001633124662 : Int) * 50000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpointPi082F01LogArgument / pow2z q11EdgeEndpointPi082F01LogK)) = N3.frac (1001633124662) 1099511627776 := root129_rup_cert (1001633124662 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082F01LogUp = N3.frac (500816562331) (549755813888) := by simp only [q11EdgeEndpointPi082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1001633124662 : Int) * 549755813888 = (500816562331 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpointPi082F01LogArgument / pow2z q11EdgeEndpointPi082F01LogK)) = q11EdgeEndpointPi082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082F01LogY_exact : logCoordinate q11EdgeEndpointPi082F01LogDown = q11EdgeEndpointPi082F01LogY := by
  have hBridge1 : q11EdgeEndpointPi082F01LogDown = N3.frac (1001633124661) (1099511627776) := by simp only [q11EdgeEndpointPi082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1001633124661 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-97878503115 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082F01LogDown - (1 : Rat)) = N3.frac (-97878503115) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1001633124661 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2101144752437 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082F01LogDown + (1 : Rat)) = N3.frac (2101144752437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-97878503115 : Int) * 1099511627776 * (2101144752437 : Int) = (-97878503115 : Int) * 1099511627776 * (2101144752437 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082F01LogDown - (1 : Rat)) / (q11EdgeEndpointPi082F01LogDown + (1 : Rat))) = N3.frac (-97878503115) (2101144752437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082F01LogDown = ((q11EdgeEndpointPi082F01LogDown - (1 : Rat)) / (q11EdgeEndpointPi082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082F01LogDown = N3.frac (-97878503115) (2101144752437) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-97878503115 : Int) * 2101144752437 = (-97878503115 : Int) * 2101144752437 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082F01LogDown = q11EdgeEndpointPi082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082F01LogH0 : Rat := ((129230460553123001812705257068553099742738101153972434761513193082570411039486595863328622265947808446629015580506594813657148 : Rat) / 129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373)
def q11EdgeEndpointPi082F01LogH1 : Rat := ((29288995201475669527436032466618698608230261614985266224425308176105197913966511247538658431564117197 : Rat) / 87752553606125384283506508406619097701744557482905625758244789064383903502994080622640651555949257351)
def q11EdgeEndpointPi082F01LogH2 : Rat := ((6635907735235845812041437119648534106956298281705069819522589275200413999968 : Rat) / 33128102946842195620868892105868968984115892165310689402368875853976088775465)
def q11EdgeEndpointPi082F01LogH3 : Rat := ((214758447508992157456269503636788273198585670203271 : Rat) / 1500771649038326615406542588874570288899550263287997)
def q11EdgeEndpointPi082F01LogH4 : Rat := ((48649123789977259774157684 : Rat) / 437066117798660659726457931)
def q11EdgeEndpointPi082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F01LogP1 : Rat := ((9580201372033064703225 : Rat) / 4414809270693542017438969)
def q11EdgeEndpointPi082F01LogP2 : Rat := ((91780258328704215414402928923999357325400625 : Rat) / 19490540896601644355929124530838575180513639782961)
def q11EdgeEndpointPi082F01LogP3 : Rat := ((879273356766201238498798927620000830011364125404712601419854515625 : Rat) / 86047020641148560054204914560698620737963356273534258187971106114223607209)
def q11EdgeEndpointPi082F01LogP4 : Rat := ((8423615818883679500889416696398850877376712952812387147572097883813385640681816750390625 : Rat) / 379881184442101230664530339422593496544348733692232146139587831447549365813827188842600223185927521)
def q11EdgeEndpointPi082F01LogP5 : Rat := ((80699935825548854219961869268612903321277577121874894490076133625565569402643979975036467918442999918447265625 : Rat) / 1677102974837031854461256773565737573070122083147674401069929831399872420107043515136643888826568514830985386301853274965849)
def q11EdgeEndpointPi082F01LogP6 : Rat := ((773121635918903405279455007992371801013589734591545335321564458785991157333155846209461459430509035642779933546655595540703369140625 : Rat) / 7404089761218246350982218794185856699191974675867179333480722371608251414586713582862121668856990919629486288878838829799243413817638751835916769681)
theorem q11EdgeEndpointPi082F01LogH6_exact : hsum (q11EdgeEndpointPi082F01LogY ^ 2) 6 0 = q11EdgeEndpointPi082F01LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge8 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082F01LogH5_exact : hsum (q11EdgeEndpointPi082F01LogY ^ 2) 5 1 = q11EdgeEndpointPi082F01LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge8 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9580201372033064703225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4414809270693542017438969 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH6)) = q11EdgeEndpointPi082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F01LogY ^ 2) 5 0 q11EdgeEndpointPi082F01LogH6 q11EdgeEndpointPi082F01LogH5 q11EdgeEndpointPi082F01LogH6_exact hBridge32
theorem q11EdgeEndpointPi082F01LogH4_exact : hsum (q11EdgeEndpointPi082F01LogY ^ 2) 4 2 = q11EdgeEndpointPi082F01LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge8 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F01LogH4 = N3.frac (48649123789977259774157684) (437066117798660659726457931) := by simp only [q11EdgeEndpointPi082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48562901977628962191828659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9580201372033064703225 : Int) * (1 : Int) * (48562901977628962191828659 : Int) = (9580201372033064703225 : Int) * 4414809270693542017438969 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH5) = N3.frac (9580201372033064703225) (48562901977628962191828659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48562901977628962191828659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (437066117798660659726457931 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48562901977628962191828659 + (9580201372033064703225 : Int) * 9) * (437066117798660659726457931 : Int) = (48649123789977259774157684 : Int) * 9 * 48562901977628962191828659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH5)) = N3.frac (48649123789977259774157684) (437066117798660659726457931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437066117798660659726457931 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (437066117798660659726457931 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48649123789977259774157684 : Int) * 437066117798660659726457931 = (48649123789977259774157684 : Int) * 437066117798660659726457931 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH5)) = q11EdgeEndpointPi082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F01LogY ^ 2) 4 1 q11EdgeEndpointPi082F01LogH5 q11EdgeEndpointPi082F01LogH4 q11EdgeEndpointPi082F01LogH5_exact hBridge32
theorem q11EdgeEndpointPi082F01LogH3_exact : hsum (q11EdgeEndpointPi082F01LogY ^ 2) 3 3 = q11EdgeEndpointPi082F01LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge8 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F01LogH3 = N3.frac (214758447508992157456269503636788273198585670203271) (1500771649038326615406542588874570288899550263287997) := by simp only [q11EdgeEndpointPi082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F01LogH4 = N3.frac (48649123789977259774157684) (437066117798660659726457931) := by simp only [q11EdgeEndpointPi082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (437066117798660659726457931 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (214395949862618087915220369839224326985650037612571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9580201372033064703225 : Int) * (48649123789977259774157684 : Int) * (214395949862618087915220369839224326985650037612571 : Int) = (51785378053438505864161971080563744705090370100 : Int) * 4414809270693542017438969 * 437066117798660659726457931 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH4) = N3.frac (51785378053438505864161971080563744705090370100) (214395949862618087915220369839224326985650037612571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (214395949862618087915220369839224326985650037612571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1500771649038326615406542588874570288899550263287997 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 214395949862618087915220369839224326985650037612571 + (51785378053438505864161971080563744705090370100 : Int) * 7) * (1500771649038326615406542588874570288899550263287997 : Int) = (214758447508992157456269503636788273198585670203271 : Int) * 7 * 214395949862618087915220369839224326985650037612571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH4)) = N3.frac (214758447508992157456269503636788273198585670203271) (1500771649038326615406542588874570288899550263287997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1500771649038326615406542588874570288899550263287997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1500771649038326615406542588874570288899550263287997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (214758447508992157456269503636788273198585670203271 : Int) * 1500771649038326615406542588874570288899550263287997 = (214758447508992157456269503636788273198585670203271 : Int) * 1500771649038326615406542588874570288899550263287997 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH4)) = q11EdgeEndpointPi082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F01LogY ^ 2) 3 2 q11EdgeEndpointPi082F01LogH4 q11EdgeEndpointPi082F01LogH3 q11EdgeEndpointPi082F01LogH4_exact hBridge32
theorem q11EdgeEndpointPi082F01LogH2_exact : hsum (q11EdgeEndpointPi082F01LogY ^ 2) 2 4 = q11EdgeEndpointPi082F01LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge8 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F01LogH2 = N3.frac (6635907735235845812041437119648534106956298281705069819522589275200413999968) (33128102946842195620868892105868968984115892165310689402368875853976088775465) := by simp only [q11EdgeEndpointPi082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F01LogH3 = N3.frac (214758447508992157456269503636788273198585670203271) (1500771649038326615406542588874570288899550263287997) := by simp only [q11EdgeEndpointPi082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1500771649038326615406542588874570288899550263287997 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6625620589368439124173778421173793796823178433062137880473775170795217755093 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9580201372033064703225 : Int) * (214758447508992157456269503636788273198585670203271 : Int) * (6625620589368439124173778421173793796823178433062137880473775170795217755093 : Int) = (2057429173481337573531739694948062026623969728586387809762820881039248975 : Int) * 4414809270693542017438969 * 1500771649038326615406542588874570288899550263287997 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH3) = N3.frac (2057429173481337573531739694948062026623969728586387809762820881039248975) (6625620589368439124173778421173793796823178433062137880473775170795217755093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6625620589368439124173778421173793796823178433062137880473775170795217755093 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33128102946842195620868892105868968984115892165310689402368875853976088775465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6625620589368439124173778421173793796823178433062137880473775170795217755093 + (2057429173481337573531739694948062026623969728586387809762820881039248975 : Int) * 5) * (33128102946842195620868892105868968984115892165310689402368875853976088775465 : Int) = (6635907735235845812041437119648534106956298281705069819522589275200413999968 : Int) * 5 * 6625620589368439124173778421173793796823178433062137880473775170795217755093 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH3)) = N3.frac (6635907735235845812041437119648534106956298281705069819522589275200413999968) (33128102946842195620868892105868968984115892165310689402368875853976088775465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33128102946842195620868892105868968984115892165310689402368875853976088775465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33128102946842195620868892105868968984115892165310689402368875853976088775465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6635907735235845812041437119648534106956298281705069819522589275200413999968 : Int) * 33128102946842195620868892105868968984115892165310689402368875853976088775465 = (6635907735235845812041437119648534106956298281705069819522589275200413999968 : Int) * 33128102946842195620868892105868968984115892165310689402368875853976088775465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH3)) = q11EdgeEndpointPi082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F01LogY ^ 2) 2 3 q11EdgeEndpointPi082F01LogH3 q11EdgeEndpointPi082F01LogH2 q11EdgeEndpointPi082F01LogH3_exact hBridge32
theorem q11EdgeEndpointPi082F01LogH1_exact : hsum (q11EdgeEndpointPi082F01LogY ^ 2) 1 5 = q11EdgeEndpointPi082F01LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge8 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F01LogH1 = N3.frac (29288995201475669527436032466618698608230261614985266224425308176105197913966511247538658431564117197) (87752553606125384283506508406619097701744557482905625758244789064383903502994080622640651555949257351) := by simp only [q11EdgeEndpointPi082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F01LogH2 = N3.frac (6635907735235845812041437119648534106956298281705069819522589275200413999968) (33128102946842195620868892105868968984115892165310689402368875853976088775465) := by simp only [q11EdgeEndpointPi082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33128102946842195620868892105868968984115892165310689402368875853976088775465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29250851202041794761168836135539699233914852494301875252748263021461301167664693540880217185316419117 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9580201372033064703225 : Int) * (6635907735235845812041437119648534106956298281705069819522589275200413999968 : Int) * (29250851202041794761168836135539699233914852494301875252748263021461301167664693540880217185316419117 : Int) = (12714666477958255422398777026333124771803040227796990559015051547965582100605902219480415415899360 : Int) * 4414809270693542017438969 * 33128102946842195620868892105868968984115892165310689402368875853976088775465 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH2) = N3.frac (12714666477958255422398777026333124771803040227796990559015051547965582100605902219480415415899360) (29250851202041794761168836135539699233914852494301875252748263021461301167664693540880217185316419117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29250851202041794761168836135539699233914852494301875252748263021461301167664693540880217185316419117 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (87752553606125384283506508406619097701744557482905625758244789064383903502994080622640651555949257351 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29250851202041794761168836135539699233914852494301875252748263021461301167664693540880217185316419117 + (12714666477958255422398777026333124771803040227796990559015051547965582100605902219480415415899360 : Int) * 3) * (87752553606125384283506508406619097701744557482905625758244789064383903502994080622640651555949257351 : Int) = (29288995201475669527436032466618698608230261614985266224425308176105197913966511247538658431564117197 : Int) * 3 * 29250851202041794761168836135539699233914852494301875252748263021461301167664693540880217185316419117 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH2)) = N3.frac (29288995201475669527436032466618698608230261614985266224425308176105197913966511247538658431564117197) (87752553606125384283506508406619097701744557482905625758244789064383903502994080622640651555949257351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87752553606125384283506508406619097701744557482905625758244789064383903502994080622640651555949257351 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87752553606125384283506508406619097701744557482905625758244789064383903502994080622640651555949257351 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29288995201475669527436032466618698608230261614985266224425308176105197913966511247538658431564117197 : Int) * 87752553606125384283506508406619097701744557482905625758244789064383903502994080622640651555949257351 = (29288995201475669527436032466618698608230261614985266224425308176105197913966511247538658431564117197 : Int) * 87752553606125384283506508406619097701744557482905625758244789064383903502994080622640651555949257351 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH2)) = q11EdgeEndpointPi082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F01LogY ^ 2) 1 4 q11EdgeEndpointPi082F01LogH2 q11EdgeEndpointPi082F01LogH1 q11EdgeEndpointPi082F01LogH2_exact hBridge32
theorem q11EdgeEndpointPi082F01LogH0_exact : hsum (q11EdgeEndpointPi082F01LogY ^ 2) 0 6 = q11EdgeEndpointPi082F01LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge8 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F01LogH0 = N3.frac (129230460553123001812705257068553099742738101153972434761513193082570411039486595863328622265947808446629015580506594813657148) (129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373) := by simp only [q11EdgeEndpointPi082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F01LogH1 = N3.frac (29288995201475669527436032466618698608230261614985266224425308176105197913966511247538658431564117197) (87752553606125384283506508406619097701744557482905625758244789064383903502994080622640651555949257351) := by simp only [q11EdgeEndpointPi082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (87752553606125384283506508406619097701744557482905625758244789064383903502994080622640651555949257351 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9580201372033064703225 : Int) * (29288995201475669527436032466618698608230261614985266224425308176105197913966511247538658431564117197 : Int) * (129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 : Int) = (93531490671549019188485503991306616338700751601505879128596064780234691244245197807042826302032804643140835263892641286775 : Int) * 4414809270693542017438969 * 87752553606125384283506508406619097701744557482905625758244789064383903502994080622640651555949257351 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH1) = N3.frac (93531490671549019188485503991306616338700751601505879128596064780234691244245197807042826302032804643140835263892641286775) (129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 + (93531490671549019188485503991306616338700751601505879128596064780234691244245197807042826302032804643140835263892641286775 : Int) * 1) * (129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 : Int) = (129230460553123001812705257068553099742738101153972434761513193082570411039486595863328622265947808446629015580506594813657148 : Int) * 1 * 129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH1)) = N3.frac (129230460553123001812705257068553099742738101153972434761513193082570411039486595863328622265947808446629015580506594813657148) (129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (129230460553123001812705257068553099742738101153972434761513193082570411039486595863328622265947808446629015580506594813657148 : Int) * 129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 = (129230460553123001812705257068553099742738101153972434761513193082570411039486595863328622265947808446629015580506594813657148 : Int) * 129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082F01LogY ^ 2) * q11EdgeEndpointPi082F01LogH1)) = q11EdgeEndpointPi082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F01LogY ^ 2) 0 5 q11EdgeEndpointPi082F01LogH1 q11EdgeEndpointPi082F01LogH0 q11EdgeEndpointPi082F01LogH1_exact hBridge32
theorem q11EdgeEndpointPi082F01LogP0_exact : (q11EdgeEndpointPi082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082F01LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082F01LogP1_exact : (q11EdgeEndpointPi082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082F01LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogP1 = N3.frac (9580201372033064703225) (4414809270693542017438969) := by simp only [q11EdgeEndpointPi082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge10 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9580201372033064703225 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 1 * 4414809270693542017438969 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01LogP0 * (q11EdgeEndpointPi082F01LogY ^ 2)) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9580201372033064703225 : Int) * 4414809270693542017438969 = (9580201372033064703225 : Int) * 4414809270693542017438969 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F01LogP0 * (q11EdgeEndpointPi082F01LogY ^ 2)) = q11EdgeEndpointPi082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F01LogY ^ 2) 0 q11EdgeEndpointPi082F01LogP0 q11EdgeEndpointPi082F01LogP1 q11EdgeEndpointPi082F01LogP0_exact hBridge19
theorem q11EdgeEndpointPi082F01LogP2_exact : (q11EdgeEndpointPi082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082F01LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogP2 = N3.frac (91780258328704215414402928923999357325400625) (19490540896601644355929124530838575180513639782961) := by simp only [q11EdgeEndpointPi082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F01LogP1 = N3.frac (9580201372033064703225) (4414809270693542017438969) := by simp only [q11EdgeEndpointPi082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge10 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge9.trans hBridge8
  have hInt11 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19490540896601644355929124530838575180513639782961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9580201372033064703225 : Int) * (9580201372033064703225 : Int) * (19490540896601644355929124530838575180513639782961 : Int) = (91780258328704215414402928923999357325400625 : Int) * 4414809270693542017438969 * 4414809270693542017438969 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01LogP1 * (q11EdgeEndpointPi082F01LogY ^ 2)) = N3.frac (91780258328704215414402928923999357325400625) (19490540896601644355929124530838575180513639782961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19490540896601644355929124530838575180513639782961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19490540896601644355929124530838575180513639782961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (91780258328704215414402928923999357325400625 : Int) * 19490540896601644355929124530838575180513639782961 = (91780258328704215414402928923999357325400625 : Int) * 19490540896601644355929124530838575180513639782961 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F01LogP1 * (q11EdgeEndpointPi082F01LogY ^ 2)) = q11EdgeEndpointPi082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F01LogY ^ 2) 1 q11EdgeEndpointPi082F01LogP1 q11EdgeEndpointPi082F01LogP2 q11EdgeEndpointPi082F01LogP1_exact hBridge19
theorem q11EdgeEndpointPi082F01LogP3_exact : (q11EdgeEndpointPi082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082F01LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogP3 = N3.frac (879273356766201238498798927620000830011364125404712601419854515625) (86047020641148560054204914560698620737963356273534258187971106114223607209) := by simp only [q11EdgeEndpointPi082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F01LogP2 = N3.frac (91780258328704215414402928923999357325400625) (19490540896601644355929124530838575180513639782961) := by simp only [q11EdgeEndpointPi082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge10 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge9.trans hBridge8
  have hInt11 : (19490540896601644355929124530838575180513639782961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (86047020641148560054204914560698620737963356273534258187971106114223607209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (91780258328704215414402928923999357325400625 : Int) * (9580201372033064703225 : Int) * (86047020641148560054204914560698620737963356273534258187971106114223607209 : Int) = (879273356766201238498798927620000830011364125404712601419854515625 : Int) * 19490540896601644355929124530838575180513639782961 * 4414809270693542017438969 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01LogP2 * (q11EdgeEndpointPi082F01LogY ^ 2)) = N3.frac (879273356766201238498798927620000830011364125404712601419854515625) (86047020641148560054204914560698620737963356273534258187971106114223607209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86047020641148560054204914560698620737963356273534258187971106114223607209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (86047020641148560054204914560698620737963356273534258187971106114223607209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (879273356766201238498798927620000830011364125404712601419854515625 : Int) * 86047020641148560054204914560698620737963356273534258187971106114223607209 = (879273356766201238498798927620000830011364125404712601419854515625 : Int) * 86047020641148560054204914560698620737963356273534258187971106114223607209 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F01LogP2 * (q11EdgeEndpointPi082F01LogY ^ 2)) = q11EdgeEndpointPi082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F01LogY ^ 2) 2 q11EdgeEndpointPi082F01LogP2 q11EdgeEndpointPi082F01LogP3 q11EdgeEndpointPi082F01LogP2_exact hBridge19
theorem q11EdgeEndpointPi082F01LogP4_exact : (q11EdgeEndpointPi082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082F01LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogP4 = N3.frac (8423615818883679500889416696398850877376712952812387147572097883813385640681816750390625) (379881184442101230664530339422593496544348733692232146139587831447549365813827188842600223185927521) := by simp only [q11EdgeEndpointPi082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F01LogP3 = N3.frac (879273356766201238498798927620000830011364125404712601419854515625) (86047020641148560054204914560698620737963356273534258187971106114223607209) := by simp only [q11EdgeEndpointPi082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge10 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge9.trans hBridge8
  have hInt11 : (86047020641148560054204914560698620737963356273534258187971106114223607209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (379881184442101230664530339422593496544348733692232146139587831447549365813827188842600223185927521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (879273356766201238498798927620000830011364125404712601419854515625 : Int) * (9580201372033064703225 : Int) * (379881184442101230664530339422593496544348733692232146139587831447549365813827188842600223185927521 : Int) = (8423615818883679500889416696398850877376712952812387147572097883813385640681816750390625 : Int) * 86047020641148560054204914560698620737963356273534258187971106114223607209 * 4414809270693542017438969 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01LogP3 * (q11EdgeEndpointPi082F01LogY ^ 2)) = N3.frac (8423615818883679500889416696398850877376712952812387147572097883813385640681816750390625) (379881184442101230664530339422593496544348733692232146139587831447549365813827188842600223185927521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (379881184442101230664530339422593496544348733692232146139587831447549365813827188842600223185927521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (379881184442101230664530339422593496544348733692232146139587831447549365813827188842600223185927521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8423615818883679500889416696398850877376712952812387147572097883813385640681816750390625 : Int) * 379881184442101230664530339422593496544348733692232146139587831447549365813827188842600223185927521 = (8423615818883679500889416696398850877376712952812387147572097883813385640681816750390625 : Int) * 379881184442101230664530339422593496544348733692232146139587831447549365813827188842600223185927521 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F01LogP3 * (q11EdgeEndpointPi082F01LogY ^ 2)) = q11EdgeEndpointPi082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F01LogY ^ 2) 3 q11EdgeEndpointPi082F01LogP3 q11EdgeEndpointPi082F01LogP4 q11EdgeEndpointPi082F01LogP3_exact hBridge19
theorem q11EdgeEndpointPi082F01LogP5_exact : (q11EdgeEndpointPi082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082F01LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogP5 = N3.frac (80699935825548854219961869268612903321277577121874894490076133625565569402643979975036467918442999918447265625) (1677102974837031854461256773565737573070122083147674401069929831399872420107043515136643888826568514830985386301853274965849) := by simp only [q11EdgeEndpointPi082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F01LogP4 = N3.frac (8423615818883679500889416696398850877376712952812387147572097883813385640681816750390625) (379881184442101230664530339422593496544348733692232146139587831447549365813827188842600223185927521) := by simp only [q11EdgeEndpointPi082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge10 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge9.trans hBridge8
  have hInt11 : (379881184442101230664530339422593496544348733692232146139587831447549365813827188842600223185927521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1677102974837031854461256773565737573070122083147674401069929831399872420107043515136643888826568514830985386301853274965849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8423615818883679500889416696398850877376712952812387147572097883813385640681816750390625 : Int) * (9580201372033064703225 : Int) * (1677102974837031854461256773565737573070122083147674401069929831399872420107043515136643888826568514830985386301853274965849 : Int) = (80699935825548854219961869268612903321277577121874894490076133625565569402643979975036467918442999918447265625 : Int) * 379881184442101230664530339422593496544348733692232146139587831447549365813827188842600223185927521 * 4414809270693542017438969 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01LogP4 * (q11EdgeEndpointPi082F01LogY ^ 2)) = N3.frac (80699935825548854219961869268612903321277577121874894490076133625565569402643979975036467918442999918447265625) (1677102974837031854461256773565737573070122083147674401069929831399872420107043515136643888826568514830985386301853274965849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1677102974837031854461256773565737573070122083147674401069929831399872420107043515136643888826568514830985386301853274965849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1677102974837031854461256773565737573070122083147674401069929831399872420107043515136643888826568514830985386301853274965849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80699935825548854219961869268612903321277577121874894490076133625565569402643979975036467918442999918447265625 : Int) * 1677102974837031854461256773565737573070122083147674401069929831399872420107043515136643888826568514830985386301853274965849 = (80699935825548854219961869268612903321277577121874894490076133625565569402643979975036467918442999918447265625 : Int) * 1677102974837031854461256773565737573070122083147674401069929831399872420107043515136643888826568514830985386301853274965849 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F01LogP4 * (q11EdgeEndpointPi082F01LogY ^ 2)) = q11EdgeEndpointPi082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F01LogY ^ 2) 4 q11EdgeEndpointPi082F01LogP4 q11EdgeEndpointPi082F01LogP5 q11EdgeEndpointPi082F01LogP4_exact hBridge19
theorem q11EdgeEndpointPi082F01LogP6_exact : (q11EdgeEndpointPi082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082F01LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082F01LogP6 = N3.frac (773121635918903405279455007992371801013589734591545335321564458785991157333155846209461459430509035642779933546655595540703369140625) (7404089761218246350982218794185856699191974675867179333480722371608251414586713582862121668856990919629486288878838829799243413817638751835916769681) := by simp only [q11EdgeEndpointPi082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F01LogP5 = N3.frac (80699935825548854219961869268612903321277577121874894490076133625565569402643979975036467918442999918447265625) (1677102974837031854461256773565737573070122083147674401069929831399872420107043515136643888826568514830985386301853274965849) := by simp only [q11EdgeEndpointPi082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge10 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge9.trans hBridge8
  have hInt11 : (1677102974837031854461256773565737573070122083147674401069929831399872420107043515136643888826568514830985386301853274965849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7404089761218246350982218794185856699191974675867179333480722371608251414586713582862121668856990919629486288878838829799243413817638751835916769681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (80699935825548854219961869268612903321277577121874894490076133625565569402643979975036467918442999918447265625 : Int) * (9580201372033064703225 : Int) * (7404089761218246350982218794185856699191974675867179333480722371608251414586713582862121668856990919629486288878838829799243413817638751835916769681 : Int) = (773121635918903405279455007992371801013589734591545335321564458785991157333155846209461459430509035642779933546655595540703369140625 : Int) * 1677102974837031854461256773565737573070122083147674401069929831399872420107043515136643888826568514830985386301853274965849 * 4414809270693542017438969 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01LogP5 * (q11EdgeEndpointPi082F01LogY ^ 2)) = N3.frac (773121635918903405279455007992371801013589734591545335321564458785991157333155846209461459430509035642779933546655595540703369140625) (7404089761218246350982218794185856699191974675867179333480722371608251414586713582862121668856990919629486288878838829799243413817638751835916769681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7404089761218246350982218794185856699191974675867179333480722371608251414586713582862121668856990919629486288878838829799243413817638751835916769681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7404089761218246350982218794185856699191974675867179333480722371608251414586713582862121668856990919629486288878838829799243413817638751835916769681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (773121635918903405279455007992371801013589734591545335321564458785991157333155846209461459430509035642779933546655595540703369140625 : Int) * 7404089761218246350982218794185856699191974675867179333480722371608251414586713582862121668856990919629486288878838829799243413817638751835916769681 = (773121635918903405279455007992371801013589734591545335321564458785991157333155846209461459430509035642779933546655595540703369140625 : Int) * 7404089761218246350982218794185856699191974675867179333480722371608251414586713582862121668856990919629486288878838829799243413817638751835916769681 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F01LogP5 * (q11EdgeEndpointPi082F01LogY ^ 2)) = q11EdgeEndpointPi082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F01LogY ^ 2) 5 q11EdgeEndpointPi082F01LogP5 q11EdgeEndpointPi082F01LogP6 q11EdgeEndpointPi082F01LogP5_exact hBridge19
def q11EdgeEndpointPi082F01LogPositive : QI := ⟨((329805586269 : Rat) / 549755813888), ((164902793135 : Rat) / 274877906944)⟩
theorem q11EdgeEndpointPi082F01LogPositive_exact : logPos q11EdgeEndpointPi082F01LogArgument q11EdgeEndpointPi082F01LogK = q11EdgeEndpointPi082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082F01LogArgument q11EdgeEndpointPi082F01LogK q11EdgeEndpointPi082F01LogDown q11EdgeEndpointPi082F01LogUp q11EdgeEndpointPi082F01LogY q11EdgeEndpointPi082F01LogH0 q11EdgeEndpointPi082F01LogP6 q11EdgeEndpointPi082F01LogPositive
    q11EdgeEndpointPi082F01LogDown_exact q11EdgeEndpointPi082F01LogUp_exact q11EdgeEndpointPi082F01LogY_exact q11EdgeEndpointPi082F01LogH0_exact q11EdgeEndpointPi082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F01LogDown = N3.frac (1001633124661) (1099511627776) := by simp only [q11EdgeEndpointPi082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F01LogUp = N3.frac (500816562331) (549755813888) := by simp only [q11EdgeEndpointPi082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082F01LogY = N3.frac (-97878503115) (2101144752437) := by simp only [q11EdgeEndpointPi082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082F01LogH0 = N3.frac (129230460553123001812705257068553099742738101153972434761513193082570411039486595863328622265947808446629015580506594813657148) (129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373) := by simp only [q11EdgeEndpointPi082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082F01LogP6 = N3.frac (773121635918903405279455007992371801013589734591545335321564458785991157333155846209461459430509035642779933546655595540703369140625) (7404089761218246350982218794185856699191974675867179333480722371608251414586713582862121668856990919629486288878838829799243413817638751835916769681) := by simp only [q11EdgeEndpointPi082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1001633124661 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2101144752437 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-97878503115 : Int) * 1 < (0 : Int) * 2101144752437 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpointPi082F01LogY) = N3.frac (97878503115) (2101144752437) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-97878503115) (2101144752437))
  have hInt18 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-97878503115 : Int) * (129230460553123001812705257068553099742738101153972434761513193082570411039486595863328622265947808446629015580506594813657148 : Int) * (271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001 : Int) = (-12648884035801734355903022150561250341712496932428276050428903351245964429135219161209556668726230927470801412745998273746584005060016020 : Int) * 2101144752437 * 129136929062451452793516771564561793126399400402370928882384597017790176348242350665521579439645775641985874745242702172370373 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogH0) = N3.frac (-12648884035801734355903022150561250341712496932428276050428903351245964429135219161209556668726230927470801412745998273746584005060016020) (271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-12648884035801734355903022150561250341712496932428276050428903351245964429135219161209556668726230927470801412745998273746584005060016020 : Int) * (271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001 : Int) = (-25297768071603468711806044301122500683424993864856552100857806702491928858270438322419113337452461854941602825491996547493168010120032040 : Int) * 1 * 271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogH0)) = N3.frac (-25297768071603468711806044301122500683424993864856552100857806702491928858270438322419113337452461854941602825491996547493168010120032040) (271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7404089761218246350982218794185856699191974675867179333480722371608251414586713582862121668856990919629486288878838829799243413817638751835916769681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15557064348356238672661812720098610529190479608262117838939835073004746936048255361732257919815095478581653932211813679326554081135765320290175020276321492462597 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (97878503115 : Int) * (773121635918903405279455007992371801013589734591545335321564458785991157333155846209461459430509035642779933546655595540703369140625 : Int) * (15557064348356238672661812720098610529190479608262117838939835073004746936048255361732257919815095478581653932211813679326554081135765320290175020276321492462597 : Int) = (75671988449562282841029244445283713221746802994550593355935466405957924611395749585993234399341524771197481752905822705962914825721658935546875 : Int) * 2101144752437 * 7404089761218246350982218794185856699191974675867179333480722371608251414586713582862121668856990919629486288878838829799243413817638751835916769681 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpointPi082F01LogY) * q11EdgeEndpointPi082F01LogP6) = N3.frac (75671988449562282841029244445283713221746802994550593355935466405957924611395749585993234399341524771197481752905822705962914825721658935546875) (15557064348356238672661812720098610529190479608262117838939835073004746936048255361732257919815095478581653932211813679326554081135765320290175020276321492462597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2101144752437 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-97878503115 : Int) * (-97878503115 : Int) * (4414809270693542017438969 : Int) = (9580201372033064703225 : Int) * 2101144752437 * 2101144752437 := by decide +kernel
  have hBridge37 : (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) = N3.frac (9580201372033064703225) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpointPi082F01LogY ^ 2) = (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogY) := pow_two q11EdgeEndpointPi082F01LogY
  have hBridge39 : (q11EdgeEndpointPi082F01LogY ^ 2) = N3.frac (9580201372033064703225) (4414809270693542017438969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4414809270693542017438969 - (9580201372033064703225 : Int) * 1) * (4414809270693542017438969 : Int) = (4405229069321508952735744 : Int) * 1 * 4414809270693542017438969 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpointPi082F01LogY ^ 2)) = N3.frac (4405229069321508952735744) (4414809270693542017438969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15557064348356238672661812720098610529190479608262117838939835073004746936048255361732257919815095478581653932211813679326554081135765320290175020276321492462597 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4414809270693542017438969 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (15523305288773690548877837336770943224472539115018726499315948317372704053726734240895178866437407704572902065332214827650805339823341251353673250254470011420672 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4405229069321508952735744 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (75671988449562282841029244445283713221746802994550593355935466405957924611395749585993234399341524771197481752905822705962914825721658935546875 : Int) * 4414809270693542017438969 * (15523305288773690548877837336770943224472539115018726499315948317372704053726734240895178866437407704572902065332214827650805339823341251353673250254470011420672 : Int) = (75671988449562282841029244445283713221746802994550593355935466405957924611395749585993234399341524771197481752905822705962914825721658935546875 : Int) * 15557064348356238672661812720098610529190479608262117838939835073004746936048255361732257919815095478581653932211813679326554081135765320290175020276321492462597 * (4405229069321508952735744 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpointPi082F01LogY) * q11EdgeEndpointPi082F01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F01LogY ^ 2))) = N3.frac (75671988449562282841029244445283713221746802994550593355935466405957924611395749585993234399341524771197481752905822705962914825721658935546875) (15523305288773690548877837336770943224472539115018726499315948317372704053726734240895178866437407704572902065332214827650805339823341251353673250254470011420672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (15523305288773690548877837336770943224472539115018726499315948317372704053726734240895178866437407704572902065332214827650805339823341251353673250254470011420672 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (7761652644386845274438918668385471612236269557509363249657974158686352026863367120447589433218703852286451032666107413825402669911670625676836625127235005710336 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (75671988449562282841029244445283713221746802994550593355935466405957924611395749585993234399341524771197481752905822705962914825721658935546875 : Int) * (7761652644386845274438918668385471612236269557509363249657974158686352026863367120447589433218703852286451032666107413825402669911670625676836625127235005710336 : Int) = (75671988449562282841029244445283713221746802994550593355935466405957924611395749585993234399341524771197481752905822705962914825721658935546875 : Int) * 1 * 15523305288773690548877837336770943224472539115018726499315948317372704053726734240895178866437407704572902065332214827650805339823341251353673250254470011420672 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpointPi082F01LogY) * q11EdgeEndpointPi082F01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F01LogY ^ 2)))) = N3.frac (75671988449562282841029244445283713221746802994550593355935466405957924611395749585993234399341524771197481752905822705962914825721658935546875) (7761652644386845274438918668385471612236269557509363249657974158686352026863367120447589433218703852286451032666107413825402669911670625676836625127235005710336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeEndpointPi082F01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeEndpointPi082F01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeEndpointPi082F01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpointPi082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((500816562331 : Int) * 1099511627776 - (1001633124661 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeEndpointPi082F01LogUp - q11EdgeEndpointPi082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1001633124661 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1001633124661 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1001633124661 : Int) = (1 : Int) * 1099511627776 * (1001633124661 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082F01LogUp - q11EdgeEndpointPi082F01LogDown) / q11EdgeEndpointPi082F01LogDown) = N3.frac (1) (1001633124661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7761652644386845274438918668385471612236269557509363249657974158686352026863367120447589433218703852286451032666107413825402669911670625676836625127235005710336 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-25297768071603468711806044301122500683424993864856552100857806702491928858270438322419113337452461854941602825491996547493168010120032040 : Int) * 7761652644386845274438918668385471612236269557509363249657974158686352026863367120447589433218703852286451032666107413825402669911670625676836625127235005710336 - (75671988449562282841029244445283713221746802994550593355935466405957924611395749585993234399341524771197481752905822705962914825721658935546875 : Int) * 271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001) * (597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872 : Int) = (-55721231648990572191609582167484780336759143952468451834870894732288533680612512224505984746908780109471999523528783511451529034094639111020342110480025503728255 : Int) * 271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001 * 7761652644386845274438918668385471612236269557509363249657974158686352026863367120447589433218703852286451032666107413825402669911670625676836625127235005710336 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F01LogY) * q11EdgeEndpointPi082F01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F01LogY ^ 2))))) = N3.frac (-55721231648990572191609582167484780336759143952468451834870894732288533680612512224505984746908780109471999523528783511451529034094639111020342110480025503728255) (597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpointPi082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (284980418023007910791300171597328812666984918560133442985374455556320717844237932336075013331337068856266369588513503486898424903487509811933717791937396736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-55721231648990572191609582167484780336759143952468451834870894732288533680612512224505984746908780109471999523528783511451529034094639111020342110480025503728255 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872) * (284980418023007910791300171597328812666984918560133442985374455556320717844237932336075013331337068856266369588513503486898424903487509811933717791937396736000000000000000000000 : Int) = (170963419516359863639018295926546250887855493403278110859684674946134278742654462838912461725260417733961391279046482788460691137212421877812378896860258004044593424288914066037 : Int) * 597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F01LogY) * q11EdgeEndpointPi082F01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F01LogY ^ 2))))) + ((q11EdgeEndpointPi082F01LogK : Rat) * L2.lo)) = N3.frac (170963419516359863639018295926546250887855493403278110859684674946134278742654462838912461725260417733961391279046482788460691137212421877812378896860258004044593424288914066037) (284980418023007910791300171597328812666984918560133442985374455556320717844237932336075013331337068856266369588513503486898424903487509811933717791937396736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7761652644386845274438918668385471612236269557509363249657974158686352026863367120447589433218703852286451032666107413825402669911670625676836625127235005710336 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-25297768071603468711806044301122500683424993864856552100857806702491928858270438322419113337452461854941602825491996547493168010120032040 : Int) * 7761652644386845274438918668385471612236269557509363249657974158686352026863367120447589433218703852286451032666107413825402669911670625676836625127235005710336 + (75671988449562282841029244445283713221746802994550593355935466405957924611395749585993234399341524771197481752905822705962914825721658935546875 : Int) * 271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001) * (597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872 : Int) = (-55721231648990560538123360934893222818255499378776615685863233571497156866550685706985594591963343866513902024933968747039339086597942392731458949344549429509505 : Int) * 271335380845398988292164789067628669980957276407624903554423717191166748568038246589186281223195752444253255534643867899446069478558349001 * 7761652644386845274438918668385471612236269557509363249657974158686352026863367120447589433218703852286451032666107413825402669911670625676836625127235005710336 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F01LogY) * q11EdgeEndpointPi082F01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F01LogY ^ 2))))) = N3.frac (-55721231648990560538123360934893222818255499378776615685863233571497156866550685706985594591963343866513902024933968747039339086597942392731458949344549429509505) (597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1001633124661 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-55721231648990560538123360934893222818255499378776615685863233571497156866550685706985594591963343866513902024933968747039339086597942392731458949344549429509505 : Int) * 1001633124661 + (1 : Int) * 597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872) * (597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872 : Int) = (-55721231648393887725590269869658619471266339202218439202051915132686838007561724854412216492774741690459893892656628691659971965888789069249269185664780202605953 : Int) * 597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872 * 1001633124661 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F01LogY) * q11EdgeEndpointPi082F01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F01LogY ^ 2))))) + ((q11EdgeEndpointPi082F01LogUp - q11EdgeEndpointPi082F01LogDown) / q11EdgeEndpointPi082F01LogDown)) = N3.frac (-55721231648393887725590269869658619471266339202218439202051915132686838007561724854412216492774741690459893892656628691659971965888789069249269185664780202605953) (597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpointPi082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (284980418023007910791300171597328812666984918560133442985374455556320717844237932336075013331337068856266369588513503486898424903487509811933717791937396736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-55721231648393887725590269869658619471266339202218439202051915132686838007561724854412216492774741690459893892656628691659971965888789069249269185664780202605953 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872) * (284980418023007910791300171597328812666984918560133442985374455556320717844237932336075013331337068856266369588513503486898424903487509811933717791937396736000000000000000000000 : Int) = (170963419516644384964423874325939307734295141787236781450543693441469817913527366367275030275466848973702988462860529179193272179369185103670890311578143946169636539969035056523 : Int) * 597647253617787086131796737465681314142192755928220970223664010218849106068479268274464386357840196626056729515290270864556005583198638177116420134797095439695872 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F01LogY) * q11EdgeEndpointPi082F01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F01LogY ^ 2))))) + ((q11EdgeEndpointPi082F01LogUp - q11EdgeEndpointPi082F01LogDown) / q11EdgeEndpointPi082F01LogDown)) + ((q11EdgeEndpointPi082F01LogK : Rat) * L2.hi)) = N3.frac (170963419516644384964423874325939307734295141787236781450543693441469817913527366367275030275466848973702988462860529179193272179369185103670890311578143946169636539969035056523) (284980418023007910791300171597328812666984918560133442985374455556320717844237932336075013331337068856266369588513503486898424903487509811933717791937396736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (284980418023007910791300171597328812666984918560133442985374455556320717844237932336075013331337068856266369588513503486898424903487509811933717791937396736000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (659611172538 : Int) * 284980418023007910791300171597328812666984918560133442985374455556320717844237932336075013331337068856266369588513503486898424903487509811933717791937396736000000000000000000000 ≤ (170963419516359863639018295926546250887855493403278110859684674946134278742654462838912461725260417733961391279046482788460691137212421877812378896860258004044593424288914066037 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (170963419516359863639018295926546250887855493403278110859684674946134278742654462838912461725260417733961391279046482788460691137212421877812378896860258004044593424288914066037 : Int) * 1099511627776 < ((659611172538 : Int)+1) * 284980418023007910791300171597328812666984918560133442985374455556320717844237932336075013331337068856266369588513503486898424903487509811933717791937396736000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F01LogY) * q11EdgeEndpointPi082F01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F01LogY ^ 2))))) + ((q11EdgeEndpointPi082F01LogK : Rat) * L2.lo))) = N3.frac (659611172538) 1099511627776 := root129_rdn_cert (659611172538 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (284980418023007910791300171597328812666984918560133442985374455556320717844237932336075013331337068856266369588513503486898424903487509811933717791937396736000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((659611172540 : Int)-1) * 284980418023007910791300171597328812666984918560133442985374455556320717844237932336075013331337068856266369588513503486898424903487509811933717791937396736000000000000000000000 < (170963419516644384964423874325939307734295141787236781450543693441469817913527366367275030275466848973702988462860529179193272179369185103670890311578143946169636539969035056523 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (170963419516644384964423874325939307734295141787236781450543693441469817913527366367275030275466848973702988462860529179193272179369185103670890311578143946169636539969035056523 : Int) * 1099511627776 ≤ (659611172540 : Int) * 284980418023007910791300171597328812666984918560133442985374455556320717844237932336075013331337068856266369588513503486898424903487509811933717791937396736000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F01LogY) * q11EdgeEndpointPi082F01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F01LogY ^ 2))))) + ((q11EdgeEndpointPi082F01LogUp - q11EdgeEndpointPi082F01LogDown) / q11EdgeEndpointPi082F01LogDown)) + ((q11EdgeEndpointPi082F01LogK : Rat) * L2.hi))) = N3.frac (659611172540) 1099511627776 := root129_rup_cert (659611172540 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpointPi082F01LogPositive.lo = N3.frac (329805586269) (549755813888) := by simp only [q11EdgeEndpointPi082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpointPi082F01LogPositive.hi = N3.frac (164902793135) (274877906944) := by simp only [q11EdgeEndpointPi082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (659611172538 : Int) * 549755813888 = (329805586269 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F01LogY) * q11EdgeEndpointPi082F01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F01LogY ^ 2))))) + ((q11EdgeEndpointPi082F01LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (659611172540 : Int) * 274877906944 = (164902793135 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082F01LogY * q11EdgeEndpointPi082F01LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F01LogY) * q11EdgeEndpointPi082F01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F01LogY ^ 2))))) + ((q11EdgeEndpointPi082F01LogUp - q11EdgeEndpointPi082F01LogDown) / q11EdgeEndpointPi082F01LogDown)) + ((q11EdgeEndpointPi082F01LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpointPi082F01LogValue : QI := ⟨((329805586269 : Rat) / 549755813888), ((164902793135 : Rat) / 274877906944)⟩
theorem q11EdgeEndpointPi082F01LogValue_exact : logI q11EdgeEndpointPi082F01LogArgument = q11EdgeEndpointPi082F01LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082F01LogArgument q11EdgeEndpointPi082F01LogK q11EdgeEndpointPi082F01LogPositive q11EdgeEndpointPi082F01LogValue q11EdgeEndpointPi082F01LogK_exact q11EdgeEndpointPi082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F01LogArgument = N3.frac (45549001) (25000000) := by simp only [q11EdgeEndpointPi082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (45549001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F01LogPositive.lo = N3.frac (329805586269) (549755813888) := by simp only [q11EdgeEndpointPi082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F01LogPositive.hi = N3.frac (164902793135) (274877906944) := by simp only [q11EdgeEndpointPi082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082F01LogValue.lo = N3.frac (329805586269) (549755813888) := by simp only [q11EdgeEndpointPi082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082F01LogValue.hi = N3.frac (164902793135) (274877906944) := by simp only [q11EdgeEndpointPi082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (329805586269 : Int) * 549755813888 = (329805586269 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F01LogPositive.lo = q11EdgeEndpointPi082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (164902793135 : Int) * 274877906944 = (164902793135 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082F01LogPositive.hi = q11EdgeEndpointPi082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082F01AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082F01AtanArgument = q11EdgeEndpointPi082F01AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082F01AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082F01AtanArgument = q11EdgeEndpointPi082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082F01AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082F01AtanMagnitude = q11EdgeEndpointPi082F01AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082F01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082F01AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082F01AtanMagnitude = q11EdgeEndpointPi082F01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082F01AtanIndex_exact : atIdx q11EdgeEndpointPi082F01AtanReduced = q11EdgeEndpointPi082F01AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082F01AtanIndex]
theorem q11EdgeEndpointPi082F01AtanRatio_exact : (q11EdgeEndpointPi082F01AtanReduced - (q11EdgeEndpointPi082F01AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082F01AtanReduced * ((q11EdgeEndpointPi082F01AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082F01AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082F01AtanReduced - ((q11EdgeEndpointPi082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F01AtanReduced * ((q11EdgeEndpointPi082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082F01AtanReduced * ((q11EdgeEndpointPi082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082F01AtanReduced - ((q11EdgeEndpointPi082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082F01AtanReduced * ((q11EdgeEndpointPi082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082F01AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082F01AtanReduced - ((q11EdgeEndpointPi082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082F01AtanReduced * ((q11EdgeEndpointPi082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082F01AtanDown_exact : rdn q11EdgeEndpointPi082F01AtanRatio = q11EdgeEndpointPi082F01AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082F01AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082F01AtanRatio) = q11EdgeEndpointPi082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082F01AtanUp_exact : rup q11EdgeEndpointPi082F01AtanRatio = q11EdgeEndpointPi082F01AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082F01AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082F01AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082F01AtanRatio) = q11EdgeEndpointPi082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082F01AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082F01AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082F01AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082F01AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F01AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082F01AtanH6_exact : hsum (-q11EdgeEndpointPi082F01AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082F01AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082F01AtanH5_exact : hsum (-q11EdgeEndpointPi082F01AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082F01AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH6)) = q11EdgeEndpointPi082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F01AtanDown ^ 2) 5 0 q11EdgeEndpointPi082F01AtanH6 q11EdgeEndpointPi082F01AtanH5 q11EdgeEndpointPi082F01AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082F01AtanH4_exact : hsum (-q11EdgeEndpointPi082F01AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082F01AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F01AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH5)) = q11EdgeEndpointPi082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F01AtanDown ^ 2) 4 1 q11EdgeEndpointPi082F01AtanH5 q11EdgeEndpointPi082F01AtanH4 q11EdgeEndpointPi082F01AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082F01AtanH3_exact : hsum (-q11EdgeEndpointPi082F01AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082F01AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F01AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F01AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH4)) = q11EdgeEndpointPi082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F01AtanDown ^ 2) 3 2 q11EdgeEndpointPi082F01AtanH4 q11EdgeEndpointPi082F01AtanH3 q11EdgeEndpointPi082F01AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082F01AtanH2_exact : hsum (-q11EdgeEndpointPi082F01AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082F01AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F01AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F01AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH3)) = q11EdgeEndpointPi082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F01AtanDown ^ 2) 2 3 q11EdgeEndpointPi082F01AtanH3 q11EdgeEndpointPi082F01AtanH2 q11EdgeEndpointPi082F01AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082F01AtanH1_exact : hsum (-q11EdgeEndpointPi082F01AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082F01AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F01AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F01AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH2)) = q11EdgeEndpointPi082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F01AtanDown ^ 2) 1 4 q11EdgeEndpointPi082F01AtanH2 q11EdgeEndpointPi082F01AtanH1 q11EdgeEndpointPi082F01AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082F01AtanH0_exact : hsum (-q11EdgeEndpointPi082F01AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082F01AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F01AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F01AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082F01AtanDown ^ 2)) * q11EdgeEndpointPi082F01AtanH1)) = q11EdgeEndpointPi082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F01AtanDown ^ 2) 0 5 q11EdgeEndpointPi082F01AtanH1 q11EdgeEndpointPi082F01AtanH0 q11EdgeEndpointPi082F01AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082F01AtanP0_exact : (q11EdgeEndpointPi082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082F01AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082F01AtanP1_exact : (q11EdgeEndpointPi082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082F01AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01AtanP0 * (q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F01AtanP0 * (q11EdgeEndpointPi082F01AtanDown ^ 2)) = q11EdgeEndpointPi082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F01AtanDown ^ 2) 0 q11EdgeEndpointPi082F01AtanP0 q11EdgeEndpointPi082F01AtanP1 q11EdgeEndpointPi082F01AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082F01AtanP2_exact : (q11EdgeEndpointPi082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082F01AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F01AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01AtanP1 * (q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F01AtanP1 * (q11EdgeEndpointPi082F01AtanDown ^ 2)) = q11EdgeEndpointPi082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F01AtanDown ^ 2) 1 q11EdgeEndpointPi082F01AtanP1 q11EdgeEndpointPi082F01AtanP2 q11EdgeEndpointPi082F01AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082F01AtanP3_exact : (q11EdgeEndpointPi082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082F01AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F01AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01AtanP2 * (q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F01AtanP2 * (q11EdgeEndpointPi082F01AtanDown ^ 2)) = q11EdgeEndpointPi082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F01AtanDown ^ 2) 2 q11EdgeEndpointPi082F01AtanP2 q11EdgeEndpointPi082F01AtanP3 q11EdgeEndpointPi082F01AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082F01AtanP4_exact : (q11EdgeEndpointPi082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082F01AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F01AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01AtanP3 * (q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F01AtanP3 * (q11EdgeEndpointPi082F01AtanDown ^ 2)) = q11EdgeEndpointPi082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F01AtanDown ^ 2) 3 q11EdgeEndpointPi082F01AtanP3 q11EdgeEndpointPi082F01AtanP4 q11EdgeEndpointPi082F01AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082F01AtanP5_exact : (q11EdgeEndpointPi082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082F01AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F01AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01AtanP4 * (q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F01AtanP4 * (q11EdgeEndpointPi082F01AtanDown ^ 2)) = q11EdgeEndpointPi082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F01AtanDown ^ 2) 4 q11EdgeEndpointPi082F01AtanP4 q11EdgeEndpointPi082F01AtanP5 q11EdgeEndpointPi082F01AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082F01AtanP6_exact : (q11EdgeEndpointPi082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082F01AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082F01AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F01AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanDown) := pow_two q11EdgeEndpointPi082F01AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F01AtanP5 * (q11EdgeEndpointPi082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F01AtanP5 * (q11EdgeEndpointPi082F01AtanDown ^ 2)) = q11EdgeEndpointPi082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F01AtanDown ^ 2) 5 q11EdgeEndpointPi082F01AtanP5 q11EdgeEndpointPi082F01AtanP6 q11EdgeEndpointPi082F01AtanP5_exact hBridge19
def q11EdgeEndpointPi082F01AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F01AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F01AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F01AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082F01AtanSeries_exact : atser q11EdgeEndpointPi082F01AtanRatio = q11EdgeEndpointPi082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082F01AtanRatio q11EdgeEndpointPi082F01AtanDown q11EdgeEndpointPi082F01AtanUp q11EdgeEndpointPi082F01AtanH0 q11EdgeEndpointPi082F01AtanP6 q11EdgeEndpointPi082F01AtanSeries
    q11EdgeEndpointPi082F01AtanDown_exact q11EdgeEndpointPi082F01AtanUp_exact q11EdgeEndpointPi082F01AtanH0_exact q11EdgeEndpointPi082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F01AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082F01AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082F01AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanH0) - ((q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanH0) + ((q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082F01AtanUp - q11EdgeEndpointPi082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanH0) + ((q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082F01AtanUp - q11EdgeEndpointPi082F01AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082F01AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082F01AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanH0) - ((q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanH0) + ((q11EdgeEndpointPi082F01AtanDown * q11EdgeEndpointPi082F01AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082F01AtanUp - q11EdgeEndpointPi082F01AtanDown)) = q11EdgeEndpointPi082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082F01AtanShifted_exact : atanS q11EdgeEndpointPi082F01AtanReduced = q11EdgeEndpointPi082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082F01AtanReduced q11EdgeEndpointPi082F01AtanRatio q11EdgeEndpointPi082F01AtanIndex q11EdgeEndpointPi082F01AtanSeries q11EdgeEndpointPi082F01AtanShifted
    q11EdgeEndpointPi082F01AtanIndex_exact q11EdgeEndpointPi082F01AtanRatio_exact q11EdgeEndpointPi082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F01AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F01AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082F01AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082F01AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082F01AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082F01AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082F01AtanSeries.lo) = q11EdgeEndpointPi082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082F01AtanSeries.hi) = q11EdgeEndpointPi082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082F01AtanPositive_exact : atanP q11EdgeEndpointPi082F01AtanMagnitude = q11EdgeEndpointPi082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082F01AtanMagnitude q11EdgeEndpointPi082F01AtanReduced q11EdgeEndpointPi082F01AtanShifted q11EdgeEndpointPi082F01AtanPositive
    q11EdgeEndpointPi082F01AtanReduced_exact q11EdgeEndpointPi082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F01AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082F01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F01AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F01AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082F01AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082F01AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F01AtanShifted.lo = q11EdgeEndpointPi082F01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082F01AtanShifted.hi = q11EdgeEndpointPi082F01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082F01AtanValue_exact : atanI q11EdgeEndpointPi082F01AtanArgument = q11EdgeEndpointPi082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082F01AtanArgument q11EdgeEndpointPi082F01AtanMagnitude q11EdgeEndpointPi082F01AtanPositive q11EdgeEndpointPi082F01AtanValue
    q11EdgeEndpointPi082F01AtanMagnitude_exact q11EdgeEndpointPi082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F01AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F01AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F01AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082F01AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082F01AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082F01AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082F01AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082F01AtanPositive.lo) = q11EdgeEndpointPi082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082F01AtanPositive.hi) = q11EdgeEndpointPi082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082F01 : EV := ⟨⟨((-1038949214827 : Rat) / 1099511627776), ((-129868651853 : Rat) / 137438953472)⟩, ⟨((329805586269 : Rat) / 1099511627776), ((164902793135 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082F01AtU_exact : edge q11EdgeEndpointPi082F01U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F01 := by
  refine q11Edge082_exact q11EdgeEndpointPi082F01U q11EdgeEndpointPi082Y q11EdgeEndpointPi082F01LogArgument q11EdgeEndpointPi082F01AtanArgument q11EdgeEndpointPi082F01LogValue q11EdgeEndpointPi082F01AtanValue q11EdgeEndpointPi082F01
    q11EdgeEndpointPi082F01LogArgument_exact q11EdgeEndpointPi082F01AtanArgument_exact q11EdgeEndpointPi082F01LogValue_exact q11EdgeEndpointPi082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F01U = N3.frac (6749) (5000) := by simp only [q11EdgeEndpointPi082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (5000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 5000 ≤ (6749 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpointPi082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082F01LogValue.lo = N3.frac (329805586269) (549755813888) := by simp only [q11EdgeEndpointPi082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082F01LogValue.hi = N3.frac (164902793135) (274877906944) := by simp only [q11EdgeEndpointPi082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (329805586269 : Int) * (1099511627776 : Int) = (329805586269 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.lo) = N3.frac (329805586269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (164902793135 : Int) * (549755813888 : Int) = (164902793135 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.hi) = N3.frac (164902793135) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082F01AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082F01AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((329805586269 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-769706041507 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.lo) - (1 : Rat)) = N3.frac (-769706041507) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6749 : Int) * (-769706041507 : Int) * (5497558138880000 : Int) = (-5194746074130743 : Int) * 5000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.lo) - (1 : Rat))) = N3.frac (-5194746074130743) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F01AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5194746074130743 : Int) * 1 + (0 : Int) * 5497558138880000) * (5497558138880000 : Int) = (-5194746074130743 : Int) * 5497558138880000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F01AtanValue.lo)) = N3.frac (-5194746074130743) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((164902793135 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-384853020753 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.hi) - (1 : Rat)) = N3.frac (-384853020753) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (6749 : Int) * (-384853020753 : Int) * (2748779069440000 : Int) = (-2597373037061997 : Int) * 5000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.hi) - (1 : Rat))) = N3.frac (-2597373037061997) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F01AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-2597373037061997 : Int) * 1 + (0 : Int) * 2748779069440000) * (2748779069440000 : Int) = (-2597373037061997 : Int) * 2748779069440000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F01AtanValue.hi)) = N3.frac (-2597373037061997) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497558138880000 : Nat) := by decide +kernel
  have hInt79 : (-1038949214827 : Int) * 5497558138880000 ≤ (-5194746074130743 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-5194746074130743 : Int) * 1099511627776 < ((-1038949214827 : Int)+1) * 5497558138880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F01AtanValue.lo))) = N3.frac (-1038949214827) 1099511627776 := root129_rdn_cert (-1038949214827 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748779069440000 : Nat) := by decide +kernel
  have hInt83 : ((-1038949214824 : Int)-1) * 2748779069440000 < (-2597373037061997 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2597373037061997 : Int) * 1099511627776 ≤ (-1038949214824 : Int) * 2748779069440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F01AtanValue.hi))) = N3.frac (-1038949214824) 1099511627776 := root129_rup_cert (-1038949214824 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082F01.g.lo = N3.frac (-1038949214827) (1099511627776) := by simp only [q11EdgeEndpointPi082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-1038949214827 : Int) * 1099511627776 = (-1038949214827 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F01AtanValue.lo))) = q11EdgeEndpointPi082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082F01.g.hi = N3.frac (-129868651853) (137438953472) := by simp only [q11EdgeEndpointPi082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-1038949214824 : Int) * 137438953472 = (-129868651853 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F01AtanValue.hi))) = q11EdgeEndpointPi082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082F01.l.lo = N3.frac (329805586269) (1099511627776) := by simp only [q11EdgeEndpointPi082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (329805586269 : Int) * 1099511627776 = (329805586269 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.lo) = q11EdgeEndpointPi082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082F01.l.hi = N3.frac (164902793135) (549755813888) := by simp only [q11EdgeEndpointPi082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (164902793135 : Int) * 549755813888 = (164902793135 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F01LogValue.hi) = q11EdgeEndpointPi082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082F01.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082F01AtanValue.lo = q11EdgeEndpointPi082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082F01.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082F01AtanValue.hi = q11EdgeEndpointPi082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082F01_exact : edge (q11EdgeEndpointPi082X + frequencyEdge 1) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F01 := by
  rw [q11EdgeEndpointPi082F01U_exact]
  exact q11EdgeEndpointPi082F01AtU_exact

end Li2Lean.P0.Q11Data
end
