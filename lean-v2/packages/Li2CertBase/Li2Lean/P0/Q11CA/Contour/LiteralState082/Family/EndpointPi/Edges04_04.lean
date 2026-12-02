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

def q11EdgeEndpointPi082P04U : Rat := ((-4501 : Rat) / 5000)
def q11EdgeEndpointPi082P04LogArgument : Rat := ((20259001 : Rat) / 25000000)
def q11EdgeEndpointPi082P04AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P04U_exact : q11EdgeEndpointPi082X - pinnedEdge 4 = q11EdgeEndpointPi082P04U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 32 - (24 : Int) * 5000) * (5000 : Int) = (-4501 : Int) * 5000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X - pinnedEdge 4) = N3.frac (-4501) (5000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082P04U = N3.frac (-4501) (5000) := by simp only [q11EdgeEndpointPi082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-4501 : Int) * 5000 = (-4501 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X - pinnedEdge 4) = q11EdgeEndpointPi082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082P04LogArgument_exact : q11EdgeEndpointPi082P04U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082P04LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082P04U = N3.frac (-4501) (5000) := by simp only [q11EdgeEndpointPi082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4501 : Int) * (-4501 : Int) * (25000000 : Int) = (20259001 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04U * q11EdgeEndpointPi082P04U) = N3.frac (20259001) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04U ^ 2) = (q11EdgeEndpointPi082P04U * q11EdgeEndpointPi082P04U) := pow_two q11EdgeEndpointPi082P04U
  have hBridge8 : (q11EdgeEndpointPi082P04U ^ 2) = N3.frac (20259001) (25000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((20259001 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (20259001 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082P04U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (20259001) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082P04LogArgument = N3.frac (20259001) (25000000) := by simp only [q11EdgeEndpointPi082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20259001 : Int) * 25000000 = (20259001 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082P04U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082P04AtanArgument_exact : q11EdgeEndpointPi082P04U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P04AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082P04U = N3.frac (-4501) (5000) := by simp only [q11EdgeEndpointPi082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082P04U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082P04U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082P04AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082P04U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082P04AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082P04LogK : Int := 0
def q11EdgeEndpointPi082P04LogDown : Rat := ((891000286665 : Rat) / 1099511627776)
def q11EdgeEndpointPi082P04LogUp : Rat := ((445500143333 : Rat) / 549755813888)
def q11EdgeEndpointPi082P04LogY : Rat := ((-208511341111 : Rat) / 1990511914441)
theorem q11EdgeEndpointPi082P04LogK_exact : logRed q11EdgeEndpointPi082P04LogArgument = q11EdgeEndpointPi082P04LogK := by
  have hBridge1 : q11EdgeEndpointPi082P04LogArgument = N3.frac (20259001) (25000000) := by simp only [q11EdgeEndpointPi082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (10741001 : Int) * 20259001 + (-8704078 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082P04LogArgument.num = (20259001 : Int) ∧ q11EdgeEndpointPi082P04LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (10741001) (-8704078) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 24 ≤ 20259001 := by decide +kernel
  have hInt6 : (20259001 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 20259001 = 24 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 24 ≤ 25000000 := by decide +kernel
  have hInt9 : (25000000 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 25000000 = 24 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20259001 : Int) * 1 * (25000000 : Int) = (20259001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P04LogArgument / pow2z (0 : Int)) = N3.frac (20259001) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (20259001 : Int) * 3 ≤ (4 : Int) * 25000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpointPi082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (25000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 25000000 ≤ (20259001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (24 : Int) - 24 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 20259001 : Int) - (Nat.log2 25000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpointPi082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeEndpointPi082P04LogDown_exact : rdn (q11EdgeEndpointPi082P04LogArgument / pow2z q11EdgeEndpointPi082P04LogK) = q11EdgeEndpointPi082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeEndpointPi082P04LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P04LogArgument = N3.frac (20259001) (25000000) := by simp only [q11EdgeEndpointPi082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20259001 : Int) * 1 * (25000000 : Int) = (20259001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04LogArgument / pow2z q11EdgeEndpointPi082P04LogK) = N3.frac (20259001) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000000 : Nat) := by decide +kernel
  have hInt17 : (891000286665 : Int) * 25000000 ≤ (20259001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (20259001 : Int) * 1099511627776 < ((891000286665 : Int)+1) * 25000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpointPi082P04LogArgument / pow2z q11EdgeEndpointPi082P04LogK)) = N3.frac (891000286665) 1099511627776 := root129_rdn_cert (891000286665 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082P04LogDown = N3.frac (891000286665) (1099511627776) := by simp only [q11EdgeEndpointPi082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (891000286665 : Int) * 1099511627776 = (891000286665 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpointPi082P04LogArgument / pow2z q11EdgeEndpointPi082P04LogK)) = q11EdgeEndpointPi082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082P04LogUp_exact : rup (q11EdgeEndpointPi082P04LogArgument / pow2z q11EdgeEndpointPi082P04LogK) = q11EdgeEndpointPi082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeEndpointPi082P04LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P04LogArgument = N3.frac (20259001) (25000000) := by simp only [q11EdgeEndpointPi082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20259001 : Int) * 1 * (25000000 : Int) = (20259001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04LogArgument / pow2z q11EdgeEndpointPi082P04LogK) = N3.frac (20259001) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000000 : Nat) := by decide +kernel
  have hInt17 : ((891000286666 : Int)-1) * 25000000 < (20259001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (20259001 : Int) * 1099511627776 ≤ (891000286666 : Int) * 25000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpointPi082P04LogArgument / pow2z q11EdgeEndpointPi082P04LogK)) = N3.frac (891000286666) 1099511627776 := root129_rup_cert (891000286666 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082P04LogUp = N3.frac (445500143333) (549755813888) := by simp only [q11EdgeEndpointPi082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (891000286666 : Int) * 549755813888 = (445500143333 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpointPi082P04LogArgument / pow2z q11EdgeEndpointPi082P04LogK)) = q11EdgeEndpointPi082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082P04LogY_exact : logCoordinate q11EdgeEndpointPi082P04LogDown = q11EdgeEndpointPi082P04LogY := by
  have hBridge1 : q11EdgeEndpointPi082P04LogDown = N3.frac (891000286665) (1099511627776) := by simp only [q11EdgeEndpointPi082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((891000286665 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-208511341111 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082P04LogDown - (1 : Rat)) = N3.frac (-208511341111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((891000286665 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1990511914441 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082P04LogDown + (1 : Rat)) = N3.frac (1990511914441) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-208511341111 : Int) * 1099511627776 * (1990511914441 : Int) = (-208511341111 : Int) * 1099511627776 * (1990511914441 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082P04LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P04LogDown + (1 : Rat))) = N3.frac (-208511341111) (1990511914441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082P04LogDown = ((q11EdgeEndpointPi082P04LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082P04LogDown = N3.frac (-208511341111) (1990511914441) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-208511341111 : Int) * 1990511914441 = (-208511341111 : Int) * 1990511914441 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082P04LogDown = q11EdgeEndpointPi082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082P04LogH0 : Rat := ((3395839679885872031576998480454355187381012847591889321169644211463284820244833232689825088174709485879931048192547122483272748 : Rat) / 3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465)
def q11EdgeEndpointPi082P04LogH1 : Rat := ((286531687256929817231879471159482355440121963400426265467170192956825246894153857896206788237274325923 : Rat) / 853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265)
def q11EdgeEndpointPi082P04LogH2 : Rat := ((43445190800441248671046835393203626683652528955304956416801741767923803488608 : Rat) / 215522158343569467970466638517523671182428337528347546084430625041905838771065)
def q11EdgeEndpointPi082P04LogH3 : Rat := ((1567538208266294927110573471825780452245297202757199 : Rat) / 10879084760136795749423092207885628999079082276105173)
def q11EdgeEndpointPi082P04LogH4 : Rat := ((43974807311194494136196180 : Rat) / 392251630471625915529905619)
def q11EdgeEndpointPi082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P04LogP1 : Rat := ((43476979371907798714321 : Rat) / 3962137681531574904342481)
def q11EdgeEndpointPi082P04LogP2 : Rat := ((1890247735305296247592932977049904860570491041 : Rat) / 15698535007412403678821200877179839825510941235361)
def q11EdgeEndpointPi082P04LogP3 : Rat := ((82182261795663797807499985302571220308067296912778575744611448898161 : Rat) / 62199757097711246167522839398996730499979318189999291799258477645571670641)
def q11EdgeEndpointPi082P04LogP4 : Rat := ((3573036500826801306126287322545104723901038682727805661620999091692478265390178547861263681 : Rat) / 246444001378952757227150489722678906079798520593333088728354046309503639013160273049642224796800321)
def q11EdgeEndpointPi082P04LogP5 : Rat := ((155344834241520462772041024722312708470347596960319487354209973338740702768448596552598337545997614584890171875601 : Rat) / 976445064250968126187333099167652281058427464323806217591586476803826950346425346072432685111918616422015669933377154736401)
def q11EdgeEndpointPi082P04LogP6 : Rat := ((6753924153851021432415262240718362415524422291034333492340832299124443161105466719785609279250458656598657347655645231368630300949181921 : Rat) / 3868809783014280545121691432745492132118029287347687118669771859754407374792564533452316174881154732914116870025653187267821020505329448211781350881)
theorem q11EdgeEndpointPi082P04LogH6_exact : hsum (q11EdgeEndpointPi082P04LogY ^ 2) 6 0 = q11EdgeEndpointPi082P04LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge8 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082P04LogH5_exact : hsum (q11EdgeEndpointPi082P04LogY ^ 2) 5 1 = q11EdgeEndpointPi082P04LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge8 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43476979371907798714321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3962137681531574904342481 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH6)) = q11EdgeEndpointPi082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P04LogY ^ 2) 5 0 q11EdgeEndpointPi082P04LogH6 q11EdgeEndpointPi082P04LogH5 q11EdgeEndpointPi082P04LogH6_exact hBridge32
theorem q11EdgeEndpointPi082P04LogH4_exact : hsum (q11EdgeEndpointPi082P04LogY ^ 2) 4 2 = q11EdgeEndpointPi082P04LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge8 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P04LogH4 = N3.frac (43974807311194494136196180) (392251630471625915529905619) := by simp only [q11EdgeEndpointPi082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43583514496847323947767291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43476979371907798714321 : Int) * (1 : Int) * (43583514496847323947767291 : Int) = (43476979371907798714321 : Int) * 3962137681531574904342481 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH5) = N3.frac (43476979371907798714321) (43583514496847323947767291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43583514496847323947767291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (392251630471625915529905619 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43583514496847323947767291 + (43476979371907798714321 : Int) * 9) * (392251630471625915529905619 : Int) = (43974807311194494136196180 : Int) * 9 * 43583514496847323947767291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH5)) = N3.frac (43974807311194494136196180) (392251630471625915529905619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392251630471625915529905619 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (392251630471625915529905619 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43974807311194494136196180 : Int) * 392251630471625915529905619 = (43974807311194494136196180 : Int) * 392251630471625915529905619 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH5)) = q11EdgeEndpointPi082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P04LogY ^ 2) 4 1 q11EdgeEndpointPi082P04LogH5 q11EdgeEndpointPi082P04LogH4 q11EdgeEndpointPi082P04LogH5_exact hBridge32
theorem q11EdgeEndpointPi082P04LogH3_exact : hsum (q11EdgeEndpointPi082P04LogY ^ 2) 3 3 = q11EdgeEndpointPi082P04LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge8 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P04LogH3 = N3.frac (1567538208266294927110573471825780452245297202757199) (10879084760136795749423092207885628999079082276105173) := by simp only [q11EdgeEndpointPi082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P04LogH4 = N3.frac (43974807311194494136196180) (392251630471625915529905619) := by simp only [q11EdgeEndpointPi082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (392251630471625915529905619 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1554154965733827964203298886840804142725583182300739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43476979371907798714321 : Int) * (43974807311194494136196180 : Int) * (1554154965733827964203298886840804142725583182300739 : Int) = (1911891790352423272467797854996615645673431493780 : Int) * 3962137681531574904342481 * 392251630471625915529905619 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH4) = N3.frac (1911891790352423272467797854996615645673431493780) (1554154965733827964203298886840804142725583182300739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1554154965733827964203298886840804142725583182300739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10879084760136795749423092207885628999079082276105173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1554154965733827964203298886840804142725583182300739 + (1911891790352423272467797854996615645673431493780 : Int) * 7) * (10879084760136795749423092207885628999079082276105173 : Int) = (1567538208266294927110573471825780452245297202757199 : Int) * 7 * 1554154965733827964203298886840804142725583182300739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH4)) = N3.frac (1567538208266294927110573471825780452245297202757199) (10879084760136795749423092207885628999079082276105173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10879084760136795749423092207885628999079082276105173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10879084760136795749423092207885628999079082276105173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1567538208266294927110573471825780452245297202757199 : Int) * 10879084760136795749423092207885628999079082276105173 = (1567538208266294927110573471825780452245297202757199 : Int) * 10879084760136795749423092207885628999079082276105173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH4)) = q11EdgeEndpointPi082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P04LogY ^ 2) 3 2 q11EdgeEndpointPi082P04LogH4 q11EdgeEndpointPi082P04LogH3 q11EdgeEndpointPi082P04LogH4_exact hBridge32
theorem q11EdgeEndpointPi082P04LogH2_exact : hsum (q11EdgeEndpointPi082P04LogY ^ 2) 2 4 = q11EdgeEndpointPi082P04LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge8 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P04LogH2 = N3.frac (43445190800441248671046835393203626683652528955304956416801741767923803488608) (215522158343569467970466638517523671182428337528347546084430625041905838771065) := by simp only [q11EdgeEndpointPi082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P04LogH3 = N3.frac (1567538208266294927110573471825780452245297202757199) (10879084760136795749423092207885628999079082276105173) := by simp only [q11EdgeEndpointPi082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10879084760136795749423092207885628999079082276105173 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43104431668713893594093327703504734236485667505669509216886125008381167754213 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43476979371907798714321 : Int) * (1567538208266294927110573471825780452245297202757199 : Int) * (43104431668713893594093327703504734236485667505669509216886125008381167754213 : Int) = (68151826345471015390701537939778489433372289927089439983123351908527146879 : Int) * 3962137681531574904342481 * 10879084760136795749423092207885628999079082276105173 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH3) = N3.frac (68151826345471015390701537939778489433372289927089439983123351908527146879) (43104431668713893594093327703504734236485667505669509216886125008381167754213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43104431668713893594093327703504734236485667505669509216886125008381167754213 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (215522158343569467970466638517523671182428337528347546084430625041905838771065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43104431668713893594093327703504734236485667505669509216886125008381167754213 + (68151826345471015390701537939778489433372289927089439983123351908527146879 : Int) * 5) * (215522158343569467970466638517523671182428337528347546084430625041905838771065 : Int) = (43445190800441248671046835393203626683652528955304956416801741767923803488608 : Int) * 5 * 43104431668713893594093327703504734236485667505669509216886125008381167754213 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH3)) = N3.frac (43445190800441248671046835393203626683652528955304956416801741767923803488608) (215522158343569467970466638517523671182428337528347546084430625041905838771065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (215522158343569467970466638517523671182428337528347546084430625041905838771065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (215522158343569467970466638517523671182428337528347546084430625041905838771065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43445190800441248671046835393203626683652528955304956416801741767923803488608 : Int) * 215522158343569467970466638517523671182428337528347546084430625041905838771065 = (43445190800441248671046835393203626683652528955304956416801741767923803488608 : Int) * 215522158343569467970466638517523671182428337528347546084430625041905838771065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH3)) = q11EdgeEndpointPi082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P04LogY ^ 2) 2 3 q11EdgeEndpointPi082P04LogH3 q11EdgeEndpointPi082P04LogH2 q11EdgeEndpointPi082P04LogH3_exact hBridge32
theorem q11EdgeEndpointPi082P04LogH1_exact : hsum (q11EdgeEndpointPi082P04LogY ^ 2) 1 5 = q11EdgeEndpointPi082P04LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge8 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P04LogH1 = N3.frac (286531687256929817231879471159482355440121963400426265467170192956825246894153857896206788237274325923) (853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265) := by simp only [q11EdgeEndpointPi082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P04LogH2 = N3.frac (43445190800441248671046835393203626683652528955304956416801741767923803488608) (215522158343569467970466638517523671182428337528347546084430625041905838771065) := by simp only [q11EdgeEndpointPi082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (215522158343569467970466638517523671182428337528347546084430625041905838771065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43476979371907798714321 : Int) * (43445190800441248671046835393203626683652528955304956416801741767923803488608 : Int) * (853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 : Int) = (1888865664239382634520655529788218917954672115126547985921269469348543833953742523870018596969955168 : Int) * 3962137681531574904342481 * 215522158343569467970466638517523671182428337528347546084430625041905838771065 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH2) = N3.frac (1888865664239382634520655529788218917954672115126547985921269469348543833953742523870018596969955168) (853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 + (1888865664239382634520655529788218917954672115126547985921269469348543833953742523870018596969955168 : Int) * 3) * (853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 : Int) = (286531687256929817231879471159482355440121963400426265467170192956825246894153857896206788237274325923 : Int) * 3 * 853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH2)) = N3.frac (286531687256929817231879471159482355440121963400426265467170192956825246894153857896206788237274325923) (853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (286531687256929817231879471159482355440121963400426265467170192956825246894153857896206788237274325923 : Int) * 853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 = (286531687256929817231879471159482355440121963400426265467170192956825246894153857896206788237274325923 : Int) * 853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH2)) = q11EdgeEndpointPi082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P04LogY ^ 2) 1 4 q11EdgeEndpointPi082P04LogH2 q11EdgeEndpointPi082P04LogH1 q11EdgeEndpointPi082P04LogH2_exact hBridge32
theorem q11EdgeEndpointPi082P04LogH0_exact : hsum (q11EdgeEndpointPi082P04LogY ^ 2) 0 6 = q11EdgeEndpointPi082P04LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge8 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P04LogH0 = N3.frac (3395839679885872031576998480454355187381012847591889321169644211463284820244833232689825088174709485879931048192547122483272748) (3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465) := by simp only [q11EdgeEndpointPi082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P04LogH1 = N3.frac (286531687256929817231879471159482355440121963400426265467170192956825246894153857896206788237274325923) (853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265) := by simp only [q11EdgeEndpointPi082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43476979371907798714321 : Int) * (286531687256929817231879471159482355440121963400426265467170192956825246894153857896206788237274325923 : Int) * (3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 : Int) = (12457532256267474337889291838440033513561683709900777214797069338024437294469408548845834261911479977646751873395281321643283 : Int) * 3962137681531574904342481 * 853928464778071303792076446889082409566501873855899152443746770462430109180600346117010308920913112265 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH1) = N3.frac (12457532256267474337889291838440033513561683709900777214797069338024437294469408548845834261911479977646751873395281321643283) (3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 + (12457532256267474337889291838440033513561683709900777214797069338024437294469408548845834261911479977646751873395281321643283 : Int) * 1) * (3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 : Int) = (3395839679885872031576998480454355187381012847591889321169644211463284820244833232689825088174709485879931048192547122483272748 : Int) * 1 * 3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH1)) = N3.frac (3395839679885872031576998480454355187381012847591889321169644211463284820244833232689825088174709485879931048192547122483272748) (3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3395839679885872031576998480454355187381012847591889321169644211463284820244833232689825088174709485879931048192547122483272748 : Int) * 3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 = (3395839679885872031576998480454355187381012847591889321169644211463284820244833232689825088174709485879931048192547122483272748 : Int) * 3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P04LogY ^ 2) * q11EdgeEndpointPi082P04LogH1)) = q11EdgeEndpointPi082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P04LogY ^ 2) 0 5 q11EdgeEndpointPi082P04LogH1 q11EdgeEndpointPi082P04LogH0 q11EdgeEndpointPi082P04LogH1_exact hBridge32
theorem q11EdgeEndpointPi082P04LogP0_exact : (q11EdgeEndpointPi082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P04LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P04LogP1_exact : (q11EdgeEndpointPi082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P04LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogP1 = N3.frac (43476979371907798714321) (3962137681531574904342481) := by simp only [q11EdgeEndpointPi082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge10 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (43476979371907798714321 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1 * 3962137681531574904342481 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04LogP0 * (q11EdgeEndpointPi082P04LogY ^ 2)) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43476979371907798714321 : Int) * 3962137681531574904342481 = (43476979371907798714321 : Int) * 3962137681531574904342481 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P04LogP0 * (q11EdgeEndpointPi082P04LogY ^ 2)) = q11EdgeEndpointPi082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P04LogY ^ 2) 0 q11EdgeEndpointPi082P04LogP0 q11EdgeEndpointPi082P04LogP1 q11EdgeEndpointPi082P04LogP0_exact hBridge19
theorem q11EdgeEndpointPi082P04LogP2_exact : (q11EdgeEndpointPi082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P04LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogP2 = N3.frac (1890247735305296247592932977049904860570491041) (15698535007412403678821200877179839825510941235361) := by simp only [q11EdgeEndpointPi082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P04LogP1 = N3.frac (43476979371907798714321) (3962137681531574904342481) := by simp only [q11EdgeEndpointPi082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge10 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge9.trans hBridge8
  have hInt11 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15698535007412403678821200877179839825510941235361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43476979371907798714321 : Int) * (43476979371907798714321 : Int) * (15698535007412403678821200877179839825510941235361 : Int) = (1890247735305296247592932977049904860570491041 : Int) * 3962137681531574904342481 * 3962137681531574904342481 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04LogP1 * (q11EdgeEndpointPi082P04LogY ^ 2)) = N3.frac (1890247735305296247592932977049904860570491041) (15698535007412403678821200877179839825510941235361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15698535007412403678821200877179839825510941235361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15698535007412403678821200877179839825510941235361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1890247735305296247592932977049904860570491041 : Int) * 15698535007412403678821200877179839825510941235361 = (1890247735305296247592932977049904860570491041 : Int) * 15698535007412403678821200877179839825510941235361 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P04LogP1 * (q11EdgeEndpointPi082P04LogY ^ 2)) = q11EdgeEndpointPi082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P04LogY ^ 2) 1 q11EdgeEndpointPi082P04LogP1 q11EdgeEndpointPi082P04LogP2 q11EdgeEndpointPi082P04LogP1_exact hBridge19
theorem q11EdgeEndpointPi082P04LogP3_exact : (q11EdgeEndpointPi082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P04LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogP3 = N3.frac (82182261795663797807499985302571220308067296912778575744611448898161) (62199757097711246167522839398996730499979318189999291799258477645571670641) := by simp only [q11EdgeEndpointPi082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P04LogP2 = N3.frac (1890247735305296247592932977049904860570491041) (15698535007412403678821200877179839825510941235361) := by simp only [q11EdgeEndpointPi082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge10 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge9.trans hBridge8
  have hInt11 : (15698535007412403678821200877179839825510941235361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62199757097711246167522839398996730499979318189999291799258477645571670641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1890247735305296247592932977049904860570491041 : Int) * (43476979371907798714321 : Int) * (62199757097711246167522839398996730499979318189999291799258477645571670641 : Int) = (82182261795663797807499985302571220308067296912778575744611448898161 : Int) * 15698535007412403678821200877179839825510941235361 * 3962137681531574904342481 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04LogP2 * (q11EdgeEndpointPi082P04LogY ^ 2)) = N3.frac (82182261795663797807499985302571220308067296912778575744611448898161) (62199757097711246167522839398996730499979318189999291799258477645571670641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62199757097711246167522839398996730499979318189999291799258477645571670641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62199757097711246167522839398996730499979318189999291799258477645571670641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82182261795663797807499985302571220308067296912778575744611448898161 : Int) * 62199757097711246167522839398996730499979318189999291799258477645571670641 = (82182261795663797807499985302571220308067296912778575744611448898161 : Int) * 62199757097711246167522839398996730499979318189999291799258477645571670641 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P04LogP2 * (q11EdgeEndpointPi082P04LogY ^ 2)) = q11EdgeEndpointPi082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P04LogY ^ 2) 2 q11EdgeEndpointPi082P04LogP2 q11EdgeEndpointPi082P04LogP3 q11EdgeEndpointPi082P04LogP2_exact hBridge19
theorem q11EdgeEndpointPi082P04LogP4_exact : (q11EdgeEndpointPi082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P04LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogP4 = N3.frac (3573036500826801306126287322545104723901038682727805661620999091692478265390178547861263681) (246444001378952757227150489722678906079798520593333088728354046309503639013160273049642224796800321) := by simp only [q11EdgeEndpointPi082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P04LogP3 = N3.frac (82182261795663797807499985302571220308067296912778575744611448898161) (62199757097711246167522839398996730499979318189999291799258477645571670641) := by simp only [q11EdgeEndpointPi082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge10 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge9.trans hBridge8
  have hInt11 : (62199757097711246167522839398996730499979318189999291799258477645571670641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (246444001378952757227150489722678906079798520593333088728354046309503639013160273049642224796800321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82182261795663797807499985302571220308067296912778575744611448898161 : Int) * (43476979371907798714321 : Int) * (246444001378952757227150489722678906079798520593333088728354046309503639013160273049642224796800321 : Int) = (3573036500826801306126287322545104723901038682727805661620999091692478265390178547861263681 : Int) * 62199757097711246167522839398996730499979318189999291799258477645571670641 * 3962137681531574904342481 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04LogP3 * (q11EdgeEndpointPi082P04LogY ^ 2)) = N3.frac (3573036500826801306126287322545104723901038682727805661620999091692478265390178547861263681) (246444001378952757227150489722678906079798520593333088728354046309503639013160273049642224796800321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (246444001378952757227150489722678906079798520593333088728354046309503639013160273049642224796800321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (246444001378952757227150489722678906079798520593333088728354046309503639013160273049642224796800321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3573036500826801306126287322545104723901038682727805661620999091692478265390178547861263681 : Int) * 246444001378952757227150489722678906079798520593333088728354046309503639013160273049642224796800321 = (3573036500826801306126287322545104723901038682727805661620999091692478265390178547861263681 : Int) * 246444001378952757227150489722678906079798520593333088728354046309503639013160273049642224796800321 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P04LogP3 * (q11EdgeEndpointPi082P04LogY ^ 2)) = q11EdgeEndpointPi082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P04LogY ^ 2) 3 q11EdgeEndpointPi082P04LogP3 q11EdgeEndpointPi082P04LogP4 q11EdgeEndpointPi082P04LogP3_exact hBridge19
theorem q11EdgeEndpointPi082P04LogP5_exact : (q11EdgeEndpointPi082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P04LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogP5 = N3.frac (155344834241520462772041024722312708470347596960319487354209973338740702768448596552598337545997614584890171875601) (976445064250968126187333099167652281058427464323806217591586476803826950346425346072432685111918616422015669933377154736401) := by simp only [q11EdgeEndpointPi082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P04LogP4 = N3.frac (3573036500826801306126287322545104723901038682727805661620999091692478265390178547861263681) (246444001378952757227150489722678906079798520593333088728354046309503639013160273049642224796800321) := by simp only [q11EdgeEndpointPi082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge10 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge9.trans hBridge8
  have hInt11 : (246444001378952757227150489722678906079798520593333088728354046309503639013160273049642224796800321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (976445064250968126187333099167652281058427464323806217591586476803826950346425346072432685111918616422015669933377154736401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3573036500826801306126287322545104723901038682727805661620999091692478265390178547861263681 : Int) * (43476979371907798714321 : Int) * (976445064250968126187333099167652281058427464323806217591586476803826950346425346072432685111918616422015669933377154736401 : Int) = (155344834241520462772041024722312708470347596960319487354209973338740702768448596552598337545997614584890171875601 : Int) * 246444001378952757227150489722678906079798520593333088728354046309503639013160273049642224796800321 * 3962137681531574904342481 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04LogP4 * (q11EdgeEndpointPi082P04LogY ^ 2)) = N3.frac (155344834241520462772041024722312708470347596960319487354209973338740702768448596552598337545997614584890171875601) (976445064250968126187333099167652281058427464323806217591586476803826950346425346072432685111918616422015669933377154736401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (976445064250968126187333099167652281058427464323806217591586476803826950346425346072432685111918616422015669933377154736401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (976445064250968126187333099167652281058427464323806217591586476803826950346425346072432685111918616422015669933377154736401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (155344834241520462772041024722312708470347596960319487354209973338740702768448596552598337545997614584890171875601 : Int) * 976445064250968126187333099167652281058427464323806217591586476803826950346425346072432685111918616422015669933377154736401 = (155344834241520462772041024722312708470347596960319487354209973338740702768448596552598337545997614584890171875601 : Int) * 976445064250968126187333099167652281058427464323806217591586476803826950346425346072432685111918616422015669933377154736401 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P04LogP4 * (q11EdgeEndpointPi082P04LogY ^ 2)) = q11EdgeEndpointPi082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P04LogY ^ 2) 4 q11EdgeEndpointPi082P04LogP4 q11EdgeEndpointPi082P04LogP5 q11EdgeEndpointPi082P04LogP4_exact hBridge19
theorem q11EdgeEndpointPi082P04LogP6_exact : (q11EdgeEndpointPi082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P04LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082P04LogP6 = N3.frac (6753924153851021432415262240718362415524422291034333492340832299124443161105466719785609279250458656598657347655645231368630300949181921) (3868809783014280545121691432745492132118029287347687118669771859754407374792564533452316174881154732914116870025653187267821020505329448211781350881) := by simp only [q11EdgeEndpointPi082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P04LogP5 = N3.frac (155344834241520462772041024722312708470347596960319487354209973338740702768448596552598337545997614584890171875601) (976445064250968126187333099167652281058427464323806217591586476803826950346425346072432685111918616422015669933377154736401) := by simp only [q11EdgeEndpointPi082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge10 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge9.trans hBridge8
  have hInt11 : (976445064250968126187333099167652281058427464323806217591586476803826950346425346072432685111918616422015669933377154736401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3868809783014280545121691432745492132118029287347687118669771859754407374792564533452316174881154732914116870025653187267821020505329448211781350881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (155344834241520462772041024722312708470347596960319487354209973338740702768448596552598337545997614584890171875601 : Int) * (43476979371907798714321 : Int) * (3868809783014280545121691432745492132118029287347687118669771859754407374792564533452316174881154732914116870025653187267821020505329448211781350881 : Int) = (6753924153851021432415262240718362415524422291034333492340832299124443161105466719785609279250458656598657347655645231368630300949181921 : Int) * 976445064250968126187333099167652281058427464323806217591586476803826950346425346072432685111918616422015669933377154736401 * 3962137681531574904342481 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04LogP5 * (q11EdgeEndpointPi082P04LogY ^ 2)) = N3.frac (6753924153851021432415262240718362415524422291034333492340832299124443161105466719785609279250458656598657347655645231368630300949181921) (3868809783014280545121691432745492132118029287347687118669771859754407374792564533452316174881154732914116870025653187267821020505329448211781350881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3868809783014280545121691432745492132118029287347687118669771859754407374792564533452316174881154732914116870025653187267821020505329448211781350881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3868809783014280545121691432745492132118029287347687118669771859754407374792564533452316174881154732914116870025653187267821020505329448211781350881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6753924153851021432415262240718362415524422291034333492340832299124443161105466719785609279250458656598657347655645231368630300949181921 : Int) * 3868809783014280545121691432745492132118029287347687118669771859754407374792564533452316174881154732914116870025653187267821020505329448211781350881 = (6753924153851021432415262240718362415524422291034333492340832299124443161105466719785609279250458656598657347655645231368630300949181921 : Int) * 3868809783014280545121691432745492132118029287347687118669771859754407374792564533452316174881154732914116870025653187267821020505329448211781350881 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P04LogP5 * (q11EdgeEndpointPi082P04LogY ^ 2)) = q11EdgeEndpointPi082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P04LogY ^ 2) 5 q11EdgeEndpointPi082P04LogP5 q11EdgeEndpointPi082P04LogP6 q11EdgeEndpointPi082P04LogP5_exact hBridge19
def q11EdgeEndpointPi082P04LogPositive : QI := ⟨((-57800401651 : Rat) / 274877906944), ((-231201606601 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082P04LogPositive_exact : logPos q11EdgeEndpointPi082P04LogArgument q11EdgeEndpointPi082P04LogK = q11EdgeEndpointPi082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082P04LogArgument q11EdgeEndpointPi082P04LogK q11EdgeEndpointPi082P04LogDown q11EdgeEndpointPi082P04LogUp q11EdgeEndpointPi082P04LogY q11EdgeEndpointPi082P04LogH0 q11EdgeEndpointPi082P04LogP6 q11EdgeEndpointPi082P04LogPositive
    q11EdgeEndpointPi082P04LogDown_exact q11EdgeEndpointPi082P04LogUp_exact q11EdgeEndpointPi082P04LogY_exact q11EdgeEndpointPi082P04LogH0_exact q11EdgeEndpointPi082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P04LogDown = N3.frac (891000286665) (1099511627776) := by simp only [q11EdgeEndpointPi082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P04LogUp = N3.frac (445500143333) (549755813888) := by simp only [q11EdgeEndpointPi082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P04LogY = N3.frac (-208511341111) (1990511914441) := by simp only [q11EdgeEndpointPi082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P04LogH0 = N3.frac (3395839679885872031576998480454355187381012847591889321169644211463284820244833232689825088174709485879931048192547122483272748) (3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465) := by simp only [q11EdgeEndpointPi082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082P04LogP6 = N3.frac (6753924153851021432415262240718362415524422291034333492340832299124443161105466719785609279250458656598657347655645231368630300949181921) (3868809783014280545121691432745492132118029287347687118669771859754407374792564533452316174881154732914116870025653187267821020505329448211781350881) := by simp only [q11EdgeEndpointPi082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (891000286665 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1990511914441 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-208511341111 : Int) * 1 < (0 : Int) * 1990511914441 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpointPi082P04LogY) = N3.frac (208511341111) (1990511914441) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-208511341111) (1990511914441))
  have hInt18 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-208511341111 : Int) * (3395839679885872031576998480454355187381012847591889321169644211463284820244833232689825088174709485879931048192547122483272748 : Int) * (6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065 : Int) = (-708071085850952108725846093419546720741554692588905889163361917674927597606618740716696955019322501973637740778835973064051181349878343028 : Int) * 1990511914441 * 3383382147629604557239109188615915153867451163881988543954847142125260382950363824140979253912798005902284296319151841161629465 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogH0) = N3.frac (-708071085850952108725846093419546720741554692588905889163361917674927597606618740716696955019322501973637740778835973064051181349878343028) (6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-708071085850952108725846093419546720741554692588905889163361917674927597606618740716696955019322501973637740778835973064051181349878343028 : Int) * (6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065 : Int) = (-1416142171701904217451692186839093441483109385177811778326723835349855195213237481433393910038645003947275481557671946128102362699756686056 : Int) * 1 * 6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogH0)) = N3.frac (-1416142171701904217451692186839093441483109385177811778326723835349855195213237481433393910038645003947275481557671946128102362699756686056) (6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3868809783014280545121691432745492132118029287347687118669771859754407374792564533452316174881154732914116870025653187267821020505329448211781350881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7700911967795825371512439097110297740614961380930551585776842737836454383685756634734207856248317463065626805789577694569983905720605637203447060753040471972521 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (208511341111 : Int) * (6753924153851021432415262240718362415524422291034333492340832299124443161105466719785609279250458656598657347655645231368630300949181921 : Int) * (7700911967795825371512439097110297740614961380930551585776842737836454383685756634734207856248317463065626805789577694569983905720605637203447060753040471972521 : Int) = (1408269783081452374170110577676944659304734738277072027834011189396383154603193099056075429214759239349245453241632759002704990066065458606025254231 : Int) * 1990511914441 * 3868809783014280545121691432745492132118029287347687118669771859754407374792564533452316174881154732914116870025653187267821020505329448211781350881 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpointPi082P04LogY) * q11EdgeEndpointPi082P04LogP6) = N3.frac (1408269783081452374170110577676944659304734738277072027834011189396383154603193099056075429214759239349245453241632759002704990066065458606025254231) (7700911967795825371512439097110297740614961380930551585776842737836454383685756634734207856248317463065626805789577694569983905720605637203447060753040471972521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1990511914441 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-208511341111 : Int) * (-208511341111 : Int) * (3962137681531574904342481 : Int) = (43476979371907798714321 : Int) * 1990511914441 * 1990511914441 := by decide +kernel
  have hBridge37 : (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) = N3.frac (43476979371907798714321) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpointPi082P04LogY ^ 2) = (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogY) := pow_two q11EdgeEndpointPi082P04LogY
  have hBridge39 : (q11EdgeEndpointPi082P04LogY ^ 2) = N3.frac (43476979371907798714321) (3962137681531574904342481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3962137681531574904342481 - (43476979371907798714321 : Int) * 1) * (3962137681531574904342481 : Int) = (3918660702159667105628160 : Int) * 1 * 3962137681531574904342481 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpointPi082P04LogY ^ 2)) = N3.frac (3918660702159667105628160) (3962137681531574904342481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7700911967795825371512439097110297740614961380930551585776842737836454383685756634734207856248317463065626805789577694569983905720605637203447060753040471972521 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3962137681531574904342481 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7616409000539191732772279388985819246009187025370081475765494553647060219033338883291889017543314152721322923932751139850300189044826011033094235755528123842560 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3918660702159667105628160 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1408269783081452374170110577676944659304734738277072027834011189396383154603193099056075429214759239349245453241632759002704990066065458606025254231 : Int) * 3962137681531574904342481 * (7616409000539191732772279388985819246009187025370081475765494553647060219033338883291889017543314152721322923932751139850300189044826011033094235755528123842560 : Int) = (1408269783081452374170110577676944659304734738277072027834011189396383154603193099056075429214759239349245453241632759002704990066065458606025254231 : Int) * 7700911967795825371512439097110297740614961380930551585776842737836454383685756634734207856248317463065626805789577694569983905720605637203447060753040471972521 * (3918660702159667105628160 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpointPi082P04LogY) * q11EdgeEndpointPi082P04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P04LogY ^ 2))) = N3.frac (1408269783081452374170110577676944659304734738277072027834011189396383154603193099056075429214759239349245453241632759002704990066065458606025254231) (7616409000539191732772279388985819246009187025370081475765494553647060219033338883291889017543314152721322923932751139850300189044826011033094235755528123842560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7616409000539191732772279388985819246009187025370081475765494553647060219033338883291889017543314152721322923932751139850300189044826011033094235755528123842560 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3808204500269595866386139694492909623004593512685040737882747276823530109516669441645944508771657076360661461966375569925150094522413005516547117877764061921280 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1408269783081452374170110577676944659304734738277072027834011189396383154603193099056075429214759239349245453241632759002704990066065458606025254231 : Int) * (3808204500269595866386139694492909623004593512685040737882747276823530109516669441645944508771657076360661461966375569925150094522413005516547117877764061921280 : Int) = (1408269783081452374170110577676944659304734738277072027834011189396383154603193099056075429214759239349245453241632759002704990066065458606025254231 : Int) * 1 * 7616409000539191732772279388985819246009187025370081475765494553647060219033338883291889017543314152721322923932751139850300189044826011033094235755528123842560 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpointPi082P04LogY) * q11EdgeEndpointPi082P04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P04LogY ^ 2)))) = N3.frac (1408269783081452374170110577676944659304734738277072027834011189396383154603193099056075429214759239349245453241632759002704990066065458606025254231) (3808204500269595866386139694492909623004593512685040737882747276823530109516669441645944508771657076360661461966375569925150094522413005516547117877764061921280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeEndpointPi082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeEndpointPi082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpointPi082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((445500143333 : Int) * 1099511627776 - (891000286665 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeEndpointPi082P04LogUp - q11EdgeEndpointPi082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (891000286665 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (891000286665 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (891000286665 : Int) = (1 : Int) * 1099511627776 * (891000286665 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P04LogUp - q11EdgeEndpointPi082P04LogDown) / q11EdgeEndpointPi082P04LogDown) = N3.frac (1) (891000286665) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3808204500269595866386139694492909623004593512685040737882747276823530109516669441645944508771657076360661461966375569925150094522413005516547117877764061921280 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1416142171701904217451692186839093441483109385177811778326723835349855195213237481433393910038645003947275481557671946128102362699756686056 : Int) * 3808204500269595866386139694492909623004593512685040737882747276823530109516669441645944508771657076360661461966375569925150094522413005516547117877764061921280 - (1408269783081452374170110577676944659304734738277072027834011189396383154603193099056075429214759239349245453241632759002704990066065458606025254231 : Int) * 6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065) * (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) = (-184979355897635304893546101896128875160242356188786467598320974247290321933789734985005599989804286443299439850323845578277841274601105642210510645352476760158593 : Int) * 6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065 * 3808204500269595866386139694492909623004593512685040737882747276823530109516669441645944508771657076360661461966375569925150094522413005516547117877764061921280 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P04LogY) * q11EdgeEndpointPi082P04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P04LogY ^ 2))))) = N3.frac (-184979355897635304893546101896128875160242356188786467598320974247290321933789734985005599989804286443299439850323845578277841274601105642210510645352476760158593) (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpointPi082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-184979355897635304893546101896128875160242356188786467598320974247290321933789734985005599989804286443299439850323845578277841274601105642210510645352476760158593 : Int) * 1 + (0 : Int) * 879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680) * (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) = (-184979355897635304893546101896128875160242356188786467598320974247290321933789734985005599989804286443299439850323845578277841274601105642210510645352476760158593 : Int) * 879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P04LogY) * q11EdgeEndpointPi082P04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P04LogY ^ 2))))) + ((q11EdgeEndpointPi082P04LogK : Rat) * L2.lo)) = N3.frac (-184979355897635304893546101896128875160242356188786467598320974247290321933789734985005599989804286443299439850323845578277841274601105642210510645352476760158593) (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3808204500269595866386139694492909623004593512685040737882747276823530109516669441645944508771657076360661461966375569925150094522413005516547117877764061921280 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1416142171701904217451692186839093441483109385177811778326723835349855195213237481433393910038645003947275481557671946128102362699756686056 : Int) * 3808204500269595866386139694492909623004593512685040737882747276823530109516669441645944508771657076360661461966375569925150094522413005516547117877764061921280 + (1408269783081452374170110577676944659304734738277072027834011189396383154603193099056075429214759239349245453241632759002704990066065458606025254231 : Int) * 6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065) * (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) = (-184979355896984684253762470899262284073355607756187680149236966970431008764288605967578924778040379595002221081744494178880206939941855936799988403476493092703871 : Int) * 6734662475963706257397797396429299435965923301375810650025592862333269662292141491468330466986427398799483132241285460884005011688224604065 * 3808204500269595866386139694492909623004593512685040737882747276823530109516669441645944508771657076360661461966375569925150094522413005516547117877764061921280 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P04LogY) * q11EdgeEndpointPi082P04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P04LogY ^ 2))))) = N3.frac (-184979355896984684253762470899262284073355607756187680149236966970431008764288605967578924778040379595002221081744494178880206939941855936799988403476493092703871) (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (891000286665 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-184979355896984684253762470899262284073355607756187680149236966970431008764288605967578924778040379595002221081744494178880206939941855936799988403476493092703871 : Int) * 891000286665 + (1 : Int) * 879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680) * (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) = (-184979355895997372293566630747079701532381603250462585348175302252014849262405472580407299404902079268587642279270778817952464160703555306623526838112892925169279 : Int) * 879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 * 891000286665 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P04LogY) * q11EdgeEndpointPi082P04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P04LogY ^ 2))))) + ((q11EdgeEndpointPi082P04LogUp - q11EdgeEndpointPi082P04LogDown) / q11EdgeEndpointPi082P04LogDown)) = N3.frac (-184979355895997372293566630747079701532381603250462585348175302252014849262405472580407299404902079268587642279270778817952464160703555306623526838112892925169279) (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpointPi082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-184979355895997372293566630747079701532381603250462585348175302252014849262405472580407299404902079268587642279270778817952464160703555306623526838112892925169279 : Int) * 1 + (0 : Int) * 879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680) * (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Int) = (-184979355895997372293566630747079701532381603250462585348175302252014849262405472580407299404902079268587642279270778817952464160703555306623526838112892925169279 : Int) * 879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P04LogY) * q11EdgeEndpointPi082P04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P04LogY ^ 2))))) + ((q11EdgeEndpointPi082P04LogUp - q11EdgeEndpointPi082P04LogDown) / q11EdgeEndpointPi082P04LogDown)) + ((q11EdgeEndpointPi082P04LogK : Rat) * L2.hi)) = N3.frac (-184979355895997372293566630747079701532381603250462585348175302252014849262405472580407299404902079268587642279270778817952464160703555306623526838112892925169279) (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Nat) := by decide +kernel
  have hInt114 : (-231201606604 : Int) * 879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 ≤ (-184979355897635304893546101896128875160242356188786467598320974247290321933789734985005599989804286443299439850323845578277841274601105642210510645352476760158593 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-184979355897635304893546101896128875160242356188786467598320974247290321933789734985005599989804286443299439850323845578277841274601105642210510645352476760158593 : Int) * 1099511627776 < ((-231201606604 : Int)+1) * 879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P04LogY) * q11EdgeEndpointPi082P04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P04LogY ^ 2))))) + ((q11EdgeEndpointPi082P04LogK : Rat) * L2.lo))) = N3.frac (-231201606604) 1099511627776 := root129_rdn_cert (-231201606604 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 : Nat) := by decide +kernel
  have hInt118 : ((-231201606601 : Int)-1) * 879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 < (-184979355895997372293566630747079701532381603250462585348175302252014849262405472580407299404902079268587642279270778817952464160703555306623526838112892925169279 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-184979355895997372293566630747079701532381603250462585348175302252014849262405472580407299404902079268587642279270778817952464160703555306623526838112892925169279 : Int) * 1099511627776 ≤ (-231201606601 : Int) * 879695239562276645135198269427862122914061101430244410450914620946235455298350641020213181526252784639312797714232756652709671834677404274322384229763498303815680 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P04LogY) * q11EdgeEndpointPi082P04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P04LogY ^ 2))))) + ((q11EdgeEndpointPi082P04LogUp - q11EdgeEndpointPi082P04LogDown) / q11EdgeEndpointPi082P04LogDown)) + ((q11EdgeEndpointPi082P04LogK : Rat) * L2.hi))) = N3.frac (-231201606601) 1099511627776 := root129_rup_cert (-231201606601 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpointPi082P04LogPositive.lo = N3.frac (-57800401651) (274877906944) := by simp only [q11EdgeEndpointPi082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpointPi082P04LogPositive.hi = N3.frac (-231201606601) (1099511627776) := by simp only [q11EdgeEndpointPi082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-231201606604 : Int) * 274877906944 = (-57800401651 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P04LogY) * q11EdgeEndpointPi082P04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P04LogY ^ 2))))) + ((q11EdgeEndpointPi082P04LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-231201606601 : Int) * 1099511627776 = (-231201606601 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P04LogY * q11EdgeEndpointPi082P04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P04LogY) * q11EdgeEndpointPi082P04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P04LogY ^ 2))))) + ((q11EdgeEndpointPi082P04LogUp - q11EdgeEndpointPi082P04LogDown) / q11EdgeEndpointPi082P04LogDown)) + ((q11EdgeEndpointPi082P04LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpointPi082P04LogValue : QI := ⟨((-57800401651 : Rat) / 274877906944), ((-231201606601 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082P04LogValue_exact : logI q11EdgeEndpointPi082P04LogArgument = q11EdgeEndpointPi082P04LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082P04LogArgument q11EdgeEndpointPi082P04LogK q11EdgeEndpointPi082P04LogPositive q11EdgeEndpointPi082P04LogValue q11EdgeEndpointPi082P04LogK_exact q11EdgeEndpointPi082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P04LogArgument = N3.frac (20259001) (25000000) := by simp only [q11EdgeEndpointPi082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (20259001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P04LogPositive.lo = N3.frac (-57800401651) (274877906944) := by simp only [q11EdgeEndpointPi082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P04LogPositive.hi = N3.frac (-231201606601) (1099511627776) := by simp only [q11EdgeEndpointPi082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P04LogValue.lo = N3.frac (-57800401651) (274877906944) := by simp only [q11EdgeEndpointPi082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P04LogValue.hi = N3.frac (-231201606601) (1099511627776) := by simp only [q11EdgeEndpointPi082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-57800401651 : Int) * 274877906944 = (-57800401651 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P04LogPositive.lo = q11EdgeEndpointPi082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-231201606601 : Int) * 1099511627776 = (-231201606601 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P04LogPositive.hi = q11EdgeEndpointPi082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082P04AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082P04AtanArgument = q11EdgeEndpointPi082P04AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P04AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P04AtanArgument = q11EdgeEndpointPi082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P04AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082P04AtanMagnitude = q11EdgeEndpointPi082P04AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P04AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P04AtanMagnitude = q11EdgeEndpointPi082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P04AtanIndex_exact : atIdx q11EdgeEndpointPi082P04AtanReduced = q11EdgeEndpointPi082P04AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082P04AtanIndex]
theorem q11EdgeEndpointPi082P04AtanRatio_exact : (q11EdgeEndpointPi082P04AtanReduced - (q11EdgeEndpointPi082P04AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082P04AtanReduced * ((q11EdgeEndpointPi082P04AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082P04AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P04AtanReduced - ((q11EdgeEndpointPi082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P04AtanReduced * ((q11EdgeEndpointPi082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082P04AtanReduced * ((q11EdgeEndpointPi082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P04AtanReduced - ((q11EdgeEndpointPi082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P04AtanReduced * ((q11EdgeEndpointPi082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082P04AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P04AtanReduced - ((q11EdgeEndpointPi082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P04AtanReduced * ((q11EdgeEndpointPi082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082P04AtanDown_exact : rdn q11EdgeEndpointPi082P04AtanRatio = q11EdgeEndpointPi082P04AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082P04AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082P04AtanRatio) = q11EdgeEndpointPi082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082P04AtanUp_exact : rup q11EdgeEndpointPi082P04AtanRatio = q11EdgeEndpointPi082P04AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082P04AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P04AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082P04AtanRatio) = q11EdgeEndpointPi082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082P04AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082P04AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082P04AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082P04AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P04AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P04AtanH6_exact : hsum (-q11EdgeEndpointPi082P04AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082P04AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082P04AtanH5_exact : hsum (-q11EdgeEndpointPi082P04AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082P04AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH6)) = q11EdgeEndpointPi082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P04AtanDown ^ 2) 5 0 q11EdgeEndpointPi082P04AtanH6 q11EdgeEndpointPi082P04AtanH5 q11EdgeEndpointPi082P04AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082P04AtanH4_exact : hsum (-q11EdgeEndpointPi082P04AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082P04AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P04AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH5)) = q11EdgeEndpointPi082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P04AtanDown ^ 2) 4 1 q11EdgeEndpointPi082P04AtanH5 q11EdgeEndpointPi082P04AtanH4 q11EdgeEndpointPi082P04AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082P04AtanH3_exact : hsum (-q11EdgeEndpointPi082P04AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082P04AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P04AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P04AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH4)) = q11EdgeEndpointPi082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P04AtanDown ^ 2) 3 2 q11EdgeEndpointPi082P04AtanH4 q11EdgeEndpointPi082P04AtanH3 q11EdgeEndpointPi082P04AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082P04AtanH2_exact : hsum (-q11EdgeEndpointPi082P04AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082P04AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P04AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P04AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH3)) = q11EdgeEndpointPi082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P04AtanDown ^ 2) 2 3 q11EdgeEndpointPi082P04AtanH3 q11EdgeEndpointPi082P04AtanH2 q11EdgeEndpointPi082P04AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082P04AtanH1_exact : hsum (-q11EdgeEndpointPi082P04AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082P04AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P04AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P04AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH2)) = q11EdgeEndpointPi082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P04AtanDown ^ 2) 1 4 q11EdgeEndpointPi082P04AtanH2 q11EdgeEndpointPi082P04AtanH1 q11EdgeEndpointPi082P04AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082P04AtanH0_exact : hsum (-q11EdgeEndpointPi082P04AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082P04AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P04AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P04AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P04AtanDown ^ 2)) * q11EdgeEndpointPi082P04AtanH1)) = q11EdgeEndpointPi082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P04AtanDown ^ 2) 0 5 q11EdgeEndpointPi082P04AtanH1 q11EdgeEndpointPi082P04AtanH0 q11EdgeEndpointPi082P04AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082P04AtanP0_exact : (q11EdgeEndpointPi082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P04AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P04AtanP1_exact : (q11EdgeEndpointPi082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P04AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04AtanP0 * (q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P04AtanP0 * (q11EdgeEndpointPi082P04AtanDown ^ 2)) = q11EdgeEndpointPi082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P04AtanDown ^ 2) 0 q11EdgeEndpointPi082P04AtanP0 q11EdgeEndpointPi082P04AtanP1 q11EdgeEndpointPi082P04AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082P04AtanP2_exact : (q11EdgeEndpointPi082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P04AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P04AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04AtanP1 * (q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P04AtanP1 * (q11EdgeEndpointPi082P04AtanDown ^ 2)) = q11EdgeEndpointPi082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P04AtanDown ^ 2) 1 q11EdgeEndpointPi082P04AtanP1 q11EdgeEndpointPi082P04AtanP2 q11EdgeEndpointPi082P04AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082P04AtanP3_exact : (q11EdgeEndpointPi082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P04AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P04AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04AtanP2 * (q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P04AtanP2 * (q11EdgeEndpointPi082P04AtanDown ^ 2)) = q11EdgeEndpointPi082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P04AtanDown ^ 2) 2 q11EdgeEndpointPi082P04AtanP2 q11EdgeEndpointPi082P04AtanP3 q11EdgeEndpointPi082P04AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082P04AtanP4_exact : (q11EdgeEndpointPi082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P04AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P04AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04AtanP3 * (q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P04AtanP3 * (q11EdgeEndpointPi082P04AtanDown ^ 2)) = q11EdgeEndpointPi082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P04AtanDown ^ 2) 3 q11EdgeEndpointPi082P04AtanP3 q11EdgeEndpointPi082P04AtanP4 q11EdgeEndpointPi082P04AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082P04AtanP5_exact : (q11EdgeEndpointPi082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P04AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P04AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04AtanP4 * (q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P04AtanP4 * (q11EdgeEndpointPi082P04AtanDown ^ 2)) = q11EdgeEndpointPi082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P04AtanDown ^ 2) 4 q11EdgeEndpointPi082P04AtanP4 q11EdgeEndpointPi082P04AtanP5 q11EdgeEndpointPi082P04AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082P04AtanP6_exact : (q11EdgeEndpointPi082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P04AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082P04AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P04AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanDown) := pow_two q11EdgeEndpointPi082P04AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P04AtanP5 * (q11EdgeEndpointPi082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P04AtanP5 * (q11EdgeEndpointPi082P04AtanDown ^ 2)) = q11EdgeEndpointPi082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P04AtanDown ^ 2) 5 q11EdgeEndpointPi082P04AtanP5 q11EdgeEndpointPi082P04AtanP6 q11EdgeEndpointPi082P04AtanP5_exact hBridge19
def q11EdgeEndpointPi082P04AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P04AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P04AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P04AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082P04AtanSeries_exact : atser q11EdgeEndpointPi082P04AtanRatio = q11EdgeEndpointPi082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082P04AtanRatio q11EdgeEndpointPi082P04AtanDown q11EdgeEndpointPi082P04AtanUp q11EdgeEndpointPi082P04AtanH0 q11EdgeEndpointPi082P04AtanP6 q11EdgeEndpointPi082P04AtanSeries
    q11EdgeEndpointPi082P04AtanDown_exact q11EdgeEndpointPi082P04AtanUp_exact q11EdgeEndpointPi082P04AtanH0_exact q11EdgeEndpointPi082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P04AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P04AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P04AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanH0) - ((q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanH0) + ((q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P04AtanUp - q11EdgeEndpointPi082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanH0) + ((q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P04AtanUp - q11EdgeEndpointPi082P04AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082P04AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082P04AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanH0) - ((q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanH0) + ((q11EdgeEndpointPi082P04AtanDown * q11EdgeEndpointPi082P04AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P04AtanUp - q11EdgeEndpointPi082P04AtanDown)) = q11EdgeEndpointPi082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082P04AtanShifted_exact : atanS q11EdgeEndpointPi082P04AtanReduced = q11EdgeEndpointPi082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082P04AtanReduced q11EdgeEndpointPi082P04AtanRatio q11EdgeEndpointPi082P04AtanIndex q11EdgeEndpointPi082P04AtanSeries q11EdgeEndpointPi082P04AtanShifted
    q11EdgeEndpointPi082P04AtanIndex_exact q11EdgeEndpointPi082P04AtanRatio_exact q11EdgeEndpointPi082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P04AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P04AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082P04AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082P04AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082P04AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082P04AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082P04AtanSeries.lo) = q11EdgeEndpointPi082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082P04AtanSeries.hi) = q11EdgeEndpointPi082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082P04AtanPositive_exact : atanP q11EdgeEndpointPi082P04AtanMagnitude = q11EdgeEndpointPi082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082P04AtanMagnitude q11EdgeEndpointPi082P04AtanReduced q11EdgeEndpointPi082P04AtanShifted q11EdgeEndpointPi082P04AtanPositive
    q11EdgeEndpointPi082P04AtanReduced_exact q11EdgeEndpointPi082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P04AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P04AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P04AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P04AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P04AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P04AtanShifted.lo = q11EdgeEndpointPi082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P04AtanShifted.hi = q11EdgeEndpointPi082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082P04AtanValue_exact : atanI q11EdgeEndpointPi082P04AtanArgument = q11EdgeEndpointPi082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082P04AtanArgument q11EdgeEndpointPi082P04AtanMagnitude q11EdgeEndpointPi082P04AtanPositive q11EdgeEndpointPi082P04AtanValue
    q11EdgeEndpointPi082P04AtanMagnitude_exact q11EdgeEndpointPi082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P04AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P04AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P04AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082P04AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082P04AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082P04AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082P04AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082P04AtanPositive.lo) = q11EdgeEndpointPi082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082P04AtanPositive.hi) = q11EdgeEndpointPi082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082P04 : EV := ⟨⟨((1093844210455 : Rat) / 1099511627776), ((1093844210457 : Rat) / 1099511627776)⟩, ⟨((-57800401651 : Rat) / 549755813888), ((-231201606601 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082P04AtU_exact : edge q11EdgeEndpointPi082P04U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P04 := by
  refine q11Edge082_exact q11EdgeEndpointPi082P04U q11EdgeEndpointPi082Y q11EdgeEndpointPi082P04LogArgument q11EdgeEndpointPi082P04AtanArgument q11EdgeEndpointPi082P04LogValue q11EdgeEndpointPi082P04AtanValue q11EdgeEndpointPi082P04
    q11EdgeEndpointPi082P04LogArgument_exact q11EdgeEndpointPi082P04AtanArgument_exact q11EdgeEndpointPi082P04LogValue_exact q11EdgeEndpointPi082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P04U = N3.frac (-4501) (5000) := by simp only [q11EdgeEndpointPi082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-4501 : Int) * 1 < (0 : Int) * 5000 := by decide +kernel
  have hBridge19 : q11EdgeEndpointPi082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082P04LogValue.lo = N3.frac (-57800401651) (274877906944) := by simp only [q11EdgeEndpointPi082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082P04LogValue.hi = N3.frac (-231201606601) (1099511627776) := by simp only [q11EdgeEndpointPi082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-57800401651 : Int) * (549755813888 : Int) = (-57800401651 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.lo) = N3.frac (-57800401651) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-231201606601 : Int) * (2199023255552 : Int) = (-231201606601 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.hi) = N3.frac (-231201606601) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082P04AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082P04AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-231201606601 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2430224862153 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.hi) - (1 : Rat)) = N3.frac (-2430224862153) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4501 : Int) * (-2430224862153 : Int) * (10995116277760000 : Int) = (10938442104550653 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.hi) - (1 : Rat))) = N3.frac (10938442104550653) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P04AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10938442104550653 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (10938442104550653 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P04AtanValue.lo)) = N3.frac (10938442104550653) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-57800401651 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-607556215539 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.lo) - (1 : Rat)) = N3.frac (-607556215539) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4501 : Int) * (-607556215539 : Int) * (2748779069440000 : Int) = (2734610526141039 : Int) * 5000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.lo) - (1 : Rat))) = N3.frac (2734610526141039) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P04AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2734610526141039 : Int) * 1 + (0 : Int) * 2748779069440000) * (2748779069440000 : Int) = (2734610526141039 : Int) * 2748779069440000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P04AtanValue.hi)) = N3.frac (2734610526141039) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt79 : (1093844210455 : Int) * 10995116277760000 ≤ (10938442104550653 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (10938442104550653 : Int) * 1099511627776 < ((1093844210455 : Int)+1) * 10995116277760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P04AtanValue.lo))) = N3.frac (1093844210455) 1099511627776 := root129_rdn_cert (1093844210455 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748779069440000 : Nat) := by decide +kernel
  have hInt83 : ((1093844210457 : Int)-1) * 2748779069440000 < (2734610526141039 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2734610526141039 : Int) * 1099511627776 ≤ (1093844210457 : Int) * 2748779069440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P04AtanValue.hi))) = N3.frac (1093844210457) 1099511627776 := root129_rup_cert (1093844210457 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082P04.g.lo = N3.frac (1093844210455) (1099511627776) := by simp only [q11EdgeEndpointPi082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1093844210455 : Int) * 1099511627776 = (1093844210455 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P04AtanValue.lo))) = q11EdgeEndpointPi082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082P04.g.hi = N3.frac (1093844210457) (1099511627776) := by simp only [q11EdgeEndpointPi082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1093844210457 : Int) * 1099511627776 = (1093844210457 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P04AtanValue.hi))) = q11EdgeEndpointPi082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082P04.l.lo = N3.frac (-57800401651) (549755813888) := by simp only [q11EdgeEndpointPi082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-57800401651 : Int) * 549755813888 = (-57800401651 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.lo) = q11EdgeEndpointPi082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082P04.l.hi = N3.frac (-231201606601) (2199023255552) := by simp only [q11EdgeEndpointPi082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-231201606601 : Int) * 2199023255552 = (-231201606601 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P04LogValue.hi) = q11EdgeEndpointPi082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082P04.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082P04AtanValue.lo = q11EdgeEndpointPi082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082P04.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082P04AtanValue.hi = q11EdgeEndpointPi082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082P04_exact : edge (q11EdgeEndpointPi082X - pinnedEdge 4) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P04 := by
  rw [q11EdgeEndpointPi082P04U_exact]
  exact q11EdgeEndpointPi082P04AtU_exact

end Li2Lean.P0.Q11Data
end
