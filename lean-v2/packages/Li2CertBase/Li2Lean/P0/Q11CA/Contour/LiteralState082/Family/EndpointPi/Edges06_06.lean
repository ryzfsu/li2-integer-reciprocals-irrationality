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

def q11EdgeEndpointPi082P06U : Rat := ((-5751 : Rat) / 5000)
def q11EdgeEndpointPi082P06LogArgument : Rat := ((33074001 : Rat) / 25000000)
def q11EdgeEndpointPi082P06AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P06U_exact : q11EdgeEndpointPi082X - pinnedEdge 6 = q11EdgeEndpointPi082P06U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 32 - (32 : Int) * 5000) * (5000 : Int) = (-5751 : Int) * 5000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X - pinnedEdge 6) = N3.frac (-5751) (5000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082P06U = N3.frac (-5751) (5000) := by simp only [q11EdgeEndpointPi082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-5751 : Int) * 5000 = (-5751 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X - pinnedEdge 6) = q11EdgeEndpointPi082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082P06LogArgument_exact : q11EdgeEndpointPi082P06U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082P06LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082P06U = N3.frac (-5751) (5000) := by simp only [q11EdgeEndpointPi082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5751 : Int) * (-5751 : Int) * (25000000 : Int) = (33074001 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06U * q11EdgeEndpointPi082P06U) = N3.frac (33074001) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06U ^ 2) = (q11EdgeEndpointPi082P06U * q11EdgeEndpointPi082P06U) := pow_two q11EdgeEndpointPi082P06U
  have hBridge8 : (q11EdgeEndpointPi082P06U ^ 2) = N3.frac (33074001) (25000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33074001 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (33074001 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082P06U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (33074001) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082P06LogArgument = N3.frac (33074001) (25000000) := by simp only [q11EdgeEndpointPi082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33074001 : Int) * 25000000 = (33074001 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082P06U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082P06AtanArgument_exact : q11EdgeEndpointPi082P06U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P06AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082P06U = N3.frac (-5751) (5000) := by simp only [q11EdgeEndpointPi082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082P06U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082P06U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082P06AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082P06U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082P06AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082P06LogK : Int := 0
def q11EdgeEndpointPi082P06LogDown : Rat := ((1454609947063 : Rat) / 1099511627776)
def q11EdgeEndpointPi082P06LogUp : Rat := ((181826243383 : Rat) / 137438953472)
def q11EdgeEndpointPi082P06LogY : Rat := ((355098319287 : Rat) / 2554121574839)
theorem q11EdgeEndpointPi082P06LogK_exact : logRed q11EdgeEndpointPi082P06LogArgument = q11EdgeEndpointPi082P06LogK := by
  have hBridge1 : q11EdgeEndpointPi082P06LogArgument = N3.frac (33074001) (25000000) := by simp only [q11EdgeEndpointPi082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-7073999 : Int) * 33074001 + (9358618 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082P06LogArgument.num = (33074001 : Int) ∧ q11EdgeEndpointPi082P06LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (-7073999) (9358618) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 24 ≤ 33074001 := by decide +kernel
  have hInt6 : (33074001 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 33074001 = 24 := N3.log2 hInt5 hInt6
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
  have hInt21 : (33074001 : Int) * 1 * (25000000 : Int) = (33074001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P06LogArgument / pow2z (0 : Int)) = N3.frac (33074001) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (33074001 : Int) * 3 ≤ (4 : Int) * 25000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpointPi082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (25000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 25000000 ≤ (33074001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (24 : Int) - 24 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33074001 : Int) - (Nat.log2 25000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpointPi082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeEndpointPi082P06LogDown_exact : rdn (q11EdgeEndpointPi082P06LogArgument / pow2z q11EdgeEndpointPi082P06LogK) = q11EdgeEndpointPi082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeEndpointPi082P06LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P06LogArgument = N3.frac (33074001) (25000000) := by simp only [q11EdgeEndpointPi082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33074001 : Int) * 1 * (25000000 : Int) = (33074001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06LogArgument / pow2z q11EdgeEndpointPi082P06LogK) = N3.frac (33074001) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000000 : Nat) := by decide +kernel
  have hInt17 : (1454609947063 : Int) * 25000000 ≤ (33074001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (33074001 : Int) * 1099511627776 < ((1454609947063 : Int)+1) * 25000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpointPi082P06LogArgument / pow2z q11EdgeEndpointPi082P06LogK)) = N3.frac (1454609947063) 1099511627776 := root129_rdn_cert (1454609947063 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082P06LogDown = N3.frac (1454609947063) (1099511627776) := by simp only [q11EdgeEndpointPi082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1454609947063 : Int) * 1099511627776 = (1454609947063 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpointPi082P06LogArgument / pow2z q11EdgeEndpointPi082P06LogK)) = q11EdgeEndpointPi082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082P06LogUp_exact : rup (q11EdgeEndpointPi082P06LogArgument / pow2z q11EdgeEndpointPi082P06LogK) = q11EdgeEndpointPi082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeEndpointPi082P06LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P06LogArgument = N3.frac (33074001) (25000000) := by simp only [q11EdgeEndpointPi082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33074001 : Int) * 1 * (25000000 : Int) = (33074001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06LogArgument / pow2z q11EdgeEndpointPi082P06LogK) = N3.frac (33074001) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000000 : Nat) := by decide +kernel
  have hInt17 : ((1454609947064 : Int)-1) * 25000000 < (33074001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (33074001 : Int) * 1099511627776 ≤ (1454609947064 : Int) * 25000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpointPi082P06LogArgument / pow2z q11EdgeEndpointPi082P06LogK)) = N3.frac (1454609947064) 1099511627776 := root129_rup_cert (1454609947064 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082P06LogUp = N3.frac (181826243383) (137438953472) := by simp only [q11EdgeEndpointPi082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1454609947064 : Int) * 137438953472 = (181826243383 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpointPi082P06LogArgument / pow2z q11EdgeEndpointPi082P06LogK)) = q11EdgeEndpointPi082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082P06LogY_exact : logCoordinate q11EdgeEndpointPi082P06LogDown = q11EdgeEndpointPi082P06LogY := by
  have hBridge1 : q11EdgeEndpointPi082P06LogDown = N3.frac (1454609947063) (1099511627776) := by simp only [q11EdgeEndpointPi082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1454609947063 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (355098319287 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082P06LogDown - (1 : Rat)) = N3.frac (355098319287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1454609947063 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2554121574839 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082P06LogDown + (1 : Rat)) = N3.frac (2554121574839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (355098319287 : Int) * 1099511627776 * (2554121574839 : Int) = (355098319287 : Int) * 1099511627776 * (2554121574839 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082P06LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P06LogDown + (1 : Rat))) = N3.frac (355098319287) (2554121574839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082P06LogDown = ((q11EdgeEndpointPi082P06LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082P06LogDown = N3.frac (355098319287) (2554121574839) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (355098319287 : Int) * 2554121574839 = (355098319287 : Int) * 2554121574839 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082P06LogDown = q11EdgeEndpointPi082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082P06LogH0 : Rat := ((4578237248486467714473230415422233950147729831066553070431054421693049056862738465509722037130036782448020004426846795261315532 : Rat) / 4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385)
def q11EdgeEndpointPi082P06LogH1 : Rat := ((705457410712517138093238546517587379733632956114478919426618712259914071023215813704130057934237675489 : Rat) / 2091772788740275485769218343116552185421361333158454536781105185100071263373457835553043896150009663555)
def q11EdgeEndpointPi082P06LogH2 : Rat := ((21676319197554778294021380000034549538827912294253128329333479062703337483872 : Rat) / 106883366218321377800454056450893394108144982923614093669167313711571544159985)
def q11EdgeEndpointPi082P06LogH3 : Rat := ((475270851791306983418099527635679149549303554068375 : Rat) / 3276853213404604247646070798246401579774684113064557)
def q11EdgeEndpointPi082P06LogH4 : Rat := ((72893760556882658022330452 : Rat) / 645830164886747294309716179)
def q11EdgeEndpointPi082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P06LogP1 : Rat := ((126094816360452196188369 : Rat) / 6523537019058053477875921)
def q11EdgeEndpointPi082P06LogP2 : Rat := ((15899902712976162840262366527226455452130880161 : Rat) / 42556535239020834385013906470732488049021871598241)
def q11EdgeEndpointPi082P06LogP3 : Rat := ((2004895312741784917802584864541952939521691519203214196507725321047409 : Rat) / 277619133034600981299880666106216608073103851749646996543291723926159854961)
def q11EdgeEndpointPi082P06LogP4 : Rat := ((252806906282106743327435342566280972271711399650841791713365704106389343050051305160543385921 : Rat) / 1811058691550022065601054842525153407291221933470523408468489337748979448808188602210427615714294081)
def q11EdgeEndpointPi082P06LogP5 : Rat := ((31877640422296298473204742541028748412776470996296623119436734912492296695746338764983353726504595846286329578552849 : Rat) / 11814508418013409690897221391158103897317884970710842082934809257871182949233317036268872461141706142241879116586649822723601)
def q11EdgeEndpointPi082P06LogP6 : Rat := ((4019605215053979552979660337084020535446877771635197111178437848318232235930437065040816334285731177376353346517309197269022540488825613281 : Rat) / 77072383026883477860041394962655372837257287463347060793366683023368878652522694202533248115921698468699068535481129083277390920155652547380556311521)
theorem q11EdgeEndpointPi082P06LogH6_exact : hsum (q11EdgeEndpointPi082P06LogY ^ 2) 6 0 = q11EdgeEndpointPi082P06LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge8 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082P06LogH5_exact : hsum (q11EdgeEndpointPi082P06LogY ^ 2) 5 1 = q11EdgeEndpointPi082P06LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge8 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126094816360452196188369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6523537019058053477875921 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH6)) = q11EdgeEndpointPi082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P06LogY ^ 2) 5 0 q11EdgeEndpointPi082P06LogH6 q11EdgeEndpointPi082P06LogH5 q11EdgeEndpointPi082P06LogH6_exact hBridge32
theorem q11EdgeEndpointPi082P06LogH4_exact : hsum (q11EdgeEndpointPi082P06LogY ^ 2) 4 2 = q11EdgeEndpointPi082P06LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge8 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P06LogH4 = N3.frac (72893760556882658022330452) (645830164886747294309716179) := by simp only [q11EdgeEndpointPi082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71758907209638588256635131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126094816360452196188369 : Int) * (1 : Int) * (71758907209638588256635131 : Int) = (126094816360452196188369 : Int) * 6523537019058053477875921 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH5) = N3.frac (126094816360452196188369) (71758907209638588256635131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71758907209638588256635131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (645830164886747294309716179 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71758907209638588256635131 + (126094816360452196188369 : Int) * 9) * (645830164886747294309716179 : Int) = (72893760556882658022330452 : Int) * 9 * 71758907209638588256635131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH5)) = N3.frac (72893760556882658022330452) (645830164886747294309716179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (645830164886747294309716179 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (645830164886747294309716179 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72893760556882658022330452 : Int) * 645830164886747294309716179 = (72893760556882658022330452 : Int) * 645830164886747294309716179 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH5)) = q11EdgeEndpointPi082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P06LogY ^ 2) 4 1 q11EdgeEndpointPi082P06LogH5 q11EdgeEndpointPi082P06LogH4 q11EdgeEndpointPi082P06LogH5_exact hBridge32
theorem q11EdgeEndpointPi082P06LogH3_exact : hsum (q11EdgeEndpointPi082P06LogY ^ 2) 3 3 = q11EdgeEndpointPi082P06LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge8 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P06LogH3 = N3.frac (475270851791306983418099527635679149549303554068375) (3276853213404604247646070798246401579774684113064557) := by simp only [q11EdgeEndpointPi082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P06LogH4 = N3.frac (72893760556882658022330452) (645830164886747294309716179) := by simp only [q11EdgeEndpointPi082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (645830164886747294309716179 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (468121887629229178235152971178057368539240587580651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126094816360452196188369 : Int) * (72893760556882658022330452 : Int) * (468121887629229178235152971178057368539240587580651 : Int) = (1021280594582543597563793779660254430008995212532 : Int) * 6523537019058053477875921 * 645830164886747294309716179 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH4) = N3.frac (1021280594582543597563793779660254430008995212532) (468121887629229178235152971178057368539240587580651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (468121887629229178235152971178057368539240587580651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3276853213404604247646070798246401579774684113064557 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 468121887629229178235152971178057368539240587580651 + (1021280594582543597563793779660254430008995212532 : Int) * 7) * (3276853213404604247646070798246401579774684113064557 : Int) = (475270851791306983418099527635679149549303554068375 : Int) * 7 * 468121887629229178235152971178057368539240587580651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH4)) = N3.frac (475270851791306983418099527635679149549303554068375) (3276853213404604247646070798246401579774684113064557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3276853213404604247646070798246401579774684113064557 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3276853213404604247646070798246401579774684113064557 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (475270851791306983418099527635679149549303554068375 : Int) * 3276853213404604247646070798246401579774684113064557 = (475270851791306983418099527635679149549303554068375 : Int) * 3276853213404604247646070798246401579774684113064557 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH4)) = q11EdgeEndpointPi082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P06LogY ^ 2) 3 2 q11EdgeEndpointPi082P06LogH4 q11EdgeEndpointPi082P06LogH3 q11EdgeEndpointPi082P06LogH4_exact hBridge32
theorem q11EdgeEndpointPi082P06LogH2_exact : hsum (q11EdgeEndpointPi082P06LogY ^ 2) 2 4 = q11EdgeEndpointPi082P06LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge8 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P06LogH2 = N3.frac (21676319197554778294021380000034549538827912294253128329333479062703337483872) (106883366218321377800454056450893394108144982923614093669167313711571544159985) := by simp only [q11EdgeEndpointPi082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P06LogH3 = N3.frac (475270851791306983418099527635679149549303554068375) (3276853213404604247646070798246401579774684113064557) := by simp only [q11EdgeEndpointPi082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3276853213404604247646070798246401579774684113064557 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21376673243664275560090811290178678821628996584722818733833462742314308831997 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126094816360452196188369 : Int) * (475270851791306983418099527635679149549303554068375 : Int) * (21376673243664275560090811290178678821628996584722818733833462742314308831997 : Int) = (59929190778100546786113741971174143439783141906061919100003264077805730375 : Int) * 6523537019058053477875921 * 3276853213404604247646070798246401579774684113064557 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH3) = N3.frac (59929190778100546786113741971174143439783141906061919100003264077805730375) (21376673243664275560090811290178678821628996584722818733833462742314308831997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21376673243664275560090811290178678821628996584722818733833462742314308831997 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (106883366218321377800454056450893394108144982923614093669167313711571544159985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21376673243664275560090811290178678821628996584722818733833462742314308831997 + (59929190778100546786113741971174143439783141906061919100003264077805730375 : Int) * 5) * (106883366218321377800454056450893394108144982923614093669167313711571544159985 : Int) = (21676319197554778294021380000034549538827912294253128329333479062703337483872 : Int) * 5 * 21376673243664275560090811290178678821628996584722818733833462742314308831997 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH3)) = N3.frac (21676319197554778294021380000034549538827912294253128329333479062703337483872) (106883366218321377800454056450893394108144982923614093669167313711571544159985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106883366218321377800454056450893394108144982923614093669167313711571544159985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (106883366218321377800454056450893394108144982923614093669167313711571544159985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21676319197554778294021380000034549538827912294253128329333479062703337483872 : Int) * 106883366218321377800454056450893394108144982923614093669167313711571544159985 = (21676319197554778294021380000034549538827912294253128329333479062703337483872 : Int) * 106883366218321377800454056450893394108144982923614093669167313711571544159985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH3)) = q11EdgeEndpointPi082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P06LogY ^ 2) 2 3 q11EdgeEndpointPi082P06LogH3 q11EdgeEndpointPi082P06LogH2 q11EdgeEndpointPi082P06LogH3_exact hBridge32
theorem q11EdgeEndpointPi082P06LogH1_exact : hsum (q11EdgeEndpointPi082P06LogY ^ 2) 1 5 = q11EdgeEndpointPi082P06LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge8 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P06LogH1 = N3.frac (705457410712517138093238546517587379733632956114478919426618712259914071023215813704130057934237675489) (2091772788740275485769218343116552185421361333158454536781105185100071263373457835553043896150009663555) := by simp only [q11EdgeEndpointPi082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P06LogH2 = N3.frac (21676319197554778294021380000034549538827912294253128329333479062703337483872) (106883366218321377800454056450893394108144982923614093669167313711571544159985) := by simp only [q11EdgeEndpointPi082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106883366218321377800454056450893394108144982923614093669167313711571544159985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (697257596246758495256406114372184061807120444386151512260368395033357087791152611851014632050003221185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126094816360452196188369 : Int) * (21676319197554778294021380000034549538827912294253128329333479062703337483872 : Int) * (697257596246758495256406114372184061807120444386151512260368395033357087791152611851014632050003221185 : Int) = (2733271488586214278944144048467772642170837242775802388750105742185661077354400617705141961411484768 : Int) * 6523537019058053477875921 * 106883366218321377800454056450893394108144982923614093669167313711571544159985 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH2) = N3.frac (2733271488586214278944144048467772642170837242775802388750105742185661077354400617705141961411484768) (697257596246758495256406114372184061807120444386151512260368395033357087791152611851014632050003221185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (697257596246758495256406114372184061807120444386151512260368395033357087791152611851014632050003221185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2091772788740275485769218343116552185421361333158454536781105185100071263373457835553043896150009663555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 697257596246758495256406114372184061807120444386151512260368395033357087791152611851014632050003221185 + (2733271488586214278944144048467772642170837242775802388750105742185661077354400617705141961411484768 : Int) * 3) * (2091772788740275485769218343116552185421361333158454536781105185100071263373457835553043896150009663555 : Int) = (705457410712517138093238546517587379733632956114478919426618712259914071023215813704130057934237675489 : Int) * 3 * 697257596246758495256406114372184061807120444386151512260368395033357087791152611851014632050003221185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH2)) = N3.frac (705457410712517138093238546517587379733632956114478919426618712259914071023215813704130057934237675489) (2091772788740275485769218343116552185421361333158454536781105185100071263373457835553043896150009663555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2091772788740275485769218343116552185421361333158454536781105185100071263373457835553043896150009663555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2091772788740275485769218343116552185421361333158454536781105185100071263373457835553043896150009663555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (705457410712517138093238546517587379733632956114478919426618712259914071023215813704130057934237675489 : Int) * 2091772788740275485769218343116552185421361333158454536781105185100071263373457835553043896150009663555 = (705457410712517138093238546517587379733632956114478919426618712259914071023215813704130057934237675489 : Int) * 2091772788740275485769218343116552185421361333158454536781105185100071263373457835553043896150009663555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH2)) = q11EdgeEndpointPi082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P06LogY ^ 2) 1 4 q11EdgeEndpointPi082P06LogH2 q11EdgeEndpointPi082P06LogH1 q11EdgeEndpointPi082P06LogH2_exact hBridge32
theorem q11EdgeEndpointPi082P06LogH0_exact : hsum (q11EdgeEndpointPi082P06LogY ^ 2) 0 6 = q11EdgeEndpointPi082P06LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge8 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P06LogH0 = N3.frac (4578237248486467714473230415422233950147729831066553070431054421693049056862738465509722037130036782448020004426846795261315532) (4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385) := by simp only [q11EdgeEndpointPi082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P06LogH1 = N3.frac (705457410712517138093238546517587379733632956114478919426618712259914071023215813704130057934237675489) (2091772788740275485769218343116552185421361333158454536781105185100071263373457835553043896150009663555) := by simp only [q11EdgeEndpointPi082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2091772788740275485769218343116552185421361333158454536781105185100071263373457835553043896150009663555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126094816360452196188369 : Int) * (705457410712517138093238546517587379733632956114478919426618712259914071023215813704130057934237675489 : Int) * (4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 : Int) = (29651507551304983477800179826363949680344117342878868501152857412643621407911406546206139590479917684896544540986613512729147 : Int) * 6523537019058053477875921 * 2091772788740275485769218343116552185421361333158454536781105185100071263373457835553043896150009663555 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH1) = N3.frac (29651507551304983477800179826363949680344117342878868501152857412643621407911406546206139590479917684896544540986613512729147) (4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 + (29651507551304983477800179826363949680344117342878868501152857412643621407911406546206139590479917684896544540986613512729147 : Int) * 1) * (4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 : Int) = (4578237248486467714473230415422233950147729831066553070431054421693049056862738465509722037130036782448020004426846795261315532 : Int) * 1 * 4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH1)) = N3.frac (4578237248486467714473230415422233950147729831066553070431054421693049056862738465509722037130036782448020004426846795261315532) (4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4578237248486467714473230415422233950147729831066553070431054421693049056862738465509722037130036782448020004426846795261315532 : Int) * 4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 = (4578237248486467714473230415422233950147729831066553070431054421693049056862738465509722037130036782448020004426846795261315532 : Int) * 4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P06LogY ^ 2) * q11EdgeEndpointPi082P06LogH1)) = q11EdgeEndpointPi082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P06LogY ^ 2) 0 5 q11EdgeEndpointPi082P06LogH1 q11EdgeEndpointPi082P06LogH0 q11EdgeEndpointPi082P06LogH1_exact hBridge32
theorem q11EdgeEndpointPi082P06LogP0_exact : (q11EdgeEndpointPi082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P06LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P06LogP1_exact : (q11EdgeEndpointPi082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P06LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogP1 = N3.frac (126094816360452196188369) (6523537019058053477875921) := by simp only [q11EdgeEndpointPi082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge10 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (126094816360452196188369 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 1 * 6523537019058053477875921 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06LogP0 * (q11EdgeEndpointPi082P06LogY ^ 2)) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (126094816360452196188369 : Int) * 6523537019058053477875921 = (126094816360452196188369 : Int) * 6523537019058053477875921 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P06LogP0 * (q11EdgeEndpointPi082P06LogY ^ 2)) = q11EdgeEndpointPi082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P06LogY ^ 2) 0 q11EdgeEndpointPi082P06LogP0 q11EdgeEndpointPi082P06LogP1 q11EdgeEndpointPi082P06LogP0_exact hBridge19
theorem q11EdgeEndpointPi082P06LogP2_exact : (q11EdgeEndpointPi082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P06LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogP2 = N3.frac (15899902712976162840262366527226455452130880161) (42556535239020834385013906470732488049021871598241) := by simp only [q11EdgeEndpointPi082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P06LogP1 = N3.frac (126094816360452196188369) (6523537019058053477875921) := by simp only [q11EdgeEndpointPi082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge10 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge9.trans hBridge8
  have hInt11 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42556535239020834385013906470732488049021871598241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (126094816360452196188369 : Int) * (126094816360452196188369 : Int) * (42556535239020834385013906470732488049021871598241 : Int) = (15899902712976162840262366527226455452130880161 : Int) * 6523537019058053477875921 * 6523537019058053477875921 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06LogP1 * (q11EdgeEndpointPi082P06LogY ^ 2)) = N3.frac (15899902712976162840262366527226455452130880161) (42556535239020834385013906470732488049021871598241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42556535239020834385013906470732488049021871598241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42556535239020834385013906470732488049021871598241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15899902712976162840262366527226455452130880161 : Int) * 42556535239020834385013906470732488049021871598241 = (15899902712976162840262366527226455452130880161 : Int) * 42556535239020834385013906470732488049021871598241 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P06LogP1 * (q11EdgeEndpointPi082P06LogY ^ 2)) = q11EdgeEndpointPi082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P06LogY ^ 2) 1 q11EdgeEndpointPi082P06LogP1 q11EdgeEndpointPi082P06LogP2 q11EdgeEndpointPi082P06LogP1_exact hBridge19
theorem q11EdgeEndpointPi082P06LogP3_exact : (q11EdgeEndpointPi082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P06LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogP3 = N3.frac (2004895312741784917802584864541952939521691519203214196507725321047409) (277619133034600981299880666106216608073103851749646996543291723926159854961) := by simp only [q11EdgeEndpointPi082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P06LogP2 = N3.frac (15899902712976162840262366527226455452130880161) (42556535239020834385013906470732488049021871598241) := by simp only [q11EdgeEndpointPi082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge10 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge9.trans hBridge8
  have hInt11 : (42556535239020834385013906470732488049021871598241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (277619133034600981299880666106216608073103851749646996543291723926159854961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15899902712976162840262366527226455452130880161 : Int) * (126094816360452196188369 : Int) * (277619133034600981299880666106216608073103851749646996543291723926159854961 : Int) = (2004895312741784917802584864541952939521691519203214196507725321047409 : Int) * 42556535239020834385013906470732488049021871598241 * 6523537019058053477875921 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06LogP2 * (q11EdgeEndpointPi082P06LogY ^ 2)) = N3.frac (2004895312741784917802584864541952939521691519203214196507725321047409) (277619133034600981299880666106216608073103851749646996543291723926159854961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (277619133034600981299880666106216608073103851749646996543291723926159854961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (277619133034600981299880666106216608073103851749646996543291723926159854961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2004895312741784917802584864541952939521691519203214196507725321047409 : Int) * 277619133034600981299880666106216608073103851749646996543291723926159854961 = (2004895312741784917802584864541952939521691519203214196507725321047409 : Int) * 277619133034600981299880666106216608073103851749646996543291723926159854961 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P06LogP2 * (q11EdgeEndpointPi082P06LogY ^ 2)) = q11EdgeEndpointPi082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P06LogY ^ 2) 2 q11EdgeEndpointPi082P06LogP2 q11EdgeEndpointPi082P06LogP3 q11EdgeEndpointPi082P06LogP2_exact hBridge19
theorem q11EdgeEndpointPi082P06LogP4_exact : (q11EdgeEndpointPi082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P06LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogP4 = N3.frac (252806906282106743327435342566280972271711399650841791713365704106389343050051305160543385921) (1811058691550022065601054842525153407291221933470523408468489337748979448808188602210427615714294081) := by simp only [q11EdgeEndpointPi082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P06LogP3 = N3.frac (2004895312741784917802584864541952939521691519203214196507725321047409) (277619133034600981299880666106216608073103851749646996543291723926159854961) := by simp only [q11EdgeEndpointPi082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge10 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge9.trans hBridge8
  have hInt11 : (277619133034600981299880666106216608073103851749646996543291723926159854961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1811058691550022065601054842525153407291221933470523408468489337748979448808188602210427615714294081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2004895312741784917802584864541952939521691519203214196507725321047409 : Int) * (126094816360452196188369 : Int) * (1811058691550022065601054842525153407291221933470523408468489337748979448808188602210427615714294081 : Int) = (252806906282106743327435342566280972271711399650841791713365704106389343050051305160543385921 : Int) * 277619133034600981299880666106216608073103851749646996543291723926159854961 * 6523537019058053477875921 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06LogP3 * (q11EdgeEndpointPi082P06LogY ^ 2)) = N3.frac (252806906282106743327435342566280972271711399650841791713365704106389343050051305160543385921) (1811058691550022065601054842525153407291221933470523408468489337748979448808188602210427615714294081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1811058691550022065601054842525153407291221933470523408468489337748979448808188602210427615714294081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1811058691550022065601054842525153407291221933470523408468489337748979448808188602210427615714294081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (252806906282106743327435342566280972271711399650841791713365704106389343050051305160543385921 : Int) * 1811058691550022065601054842525153407291221933470523408468489337748979448808188602210427615714294081 = (252806906282106743327435342566280972271711399650841791713365704106389343050051305160543385921 : Int) * 1811058691550022065601054842525153407291221933470523408468489337748979448808188602210427615714294081 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P06LogP3 * (q11EdgeEndpointPi082P06LogY ^ 2)) = q11EdgeEndpointPi082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P06LogY ^ 2) 3 q11EdgeEndpointPi082P06LogP3 q11EdgeEndpointPi082P06LogP4 q11EdgeEndpointPi082P06LogP3_exact hBridge19
theorem q11EdgeEndpointPi082P06LogP5_exact : (q11EdgeEndpointPi082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P06LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogP5 = N3.frac (31877640422296298473204742541028748412776470996296623119436734912492296695746338764983353726504595846286329578552849) (11814508418013409690897221391158103897317884970710842082934809257871182949233317036268872461141706142241879116586649822723601) := by simp only [q11EdgeEndpointPi082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P06LogP4 = N3.frac (252806906282106743327435342566280972271711399650841791713365704106389343050051305160543385921) (1811058691550022065601054842525153407291221933470523408468489337748979448808188602210427615714294081) := by simp only [q11EdgeEndpointPi082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge10 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge9.trans hBridge8
  have hInt11 : (1811058691550022065601054842525153407291221933470523408468489337748979448808188602210427615714294081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11814508418013409690897221391158103897317884970710842082934809257871182949233317036268872461141706142241879116586649822723601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (252806906282106743327435342566280972271711399650841791713365704106389343050051305160543385921 : Int) * (126094816360452196188369 : Int) * (11814508418013409690897221391158103897317884970710842082934809257871182949233317036268872461141706142241879116586649822723601 : Int) = (31877640422296298473204742541028748412776470996296623119436734912492296695746338764983353726504595846286329578552849 : Int) * 1811058691550022065601054842525153407291221933470523408468489337748979448808188602210427615714294081 * 6523537019058053477875921 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06LogP4 * (q11EdgeEndpointPi082P06LogY ^ 2)) = N3.frac (31877640422296298473204742541028748412776470996296623119436734912492296695746338764983353726504595846286329578552849) (11814508418013409690897221391158103897317884970710842082934809257871182949233317036268872461141706142241879116586649822723601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11814508418013409690897221391158103897317884970710842082934809257871182949233317036268872461141706142241879116586649822723601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11814508418013409690897221391158103897317884970710842082934809257871182949233317036268872461141706142241879116586649822723601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31877640422296298473204742541028748412776470996296623119436734912492296695746338764983353726504595846286329578552849 : Int) * 11814508418013409690897221391158103897317884970710842082934809257871182949233317036268872461141706142241879116586649822723601 = (31877640422296298473204742541028748412776470996296623119436734912492296695746338764983353726504595846286329578552849 : Int) * 11814508418013409690897221391158103897317884970710842082934809257871182949233317036268872461141706142241879116586649822723601 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P06LogP4 * (q11EdgeEndpointPi082P06LogY ^ 2)) = q11EdgeEndpointPi082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P06LogY ^ 2) 4 q11EdgeEndpointPi082P06LogP4 q11EdgeEndpointPi082P06LogP5 q11EdgeEndpointPi082P06LogP4_exact hBridge19
theorem q11EdgeEndpointPi082P06LogP6_exact : (q11EdgeEndpointPi082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P06LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082P06LogP6 = N3.frac (4019605215053979552979660337084020535446877771635197111178437848318232235930437065040816334285731177376353346517309197269022540488825613281) (77072383026883477860041394962655372837257287463347060793366683023368878652522694202533248115921698468699068535481129083277390920155652547380556311521) := by simp only [q11EdgeEndpointPi082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P06LogP5 = N3.frac (31877640422296298473204742541028748412776470996296623119436734912492296695746338764983353726504595846286329578552849) (11814508418013409690897221391158103897317884970710842082934809257871182949233317036268872461141706142241879116586649822723601) := by simp only [q11EdgeEndpointPi082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge10 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge9.trans hBridge8
  have hInt11 : (11814508418013409690897221391158103897317884970710842082934809257871182949233317036268872461141706142241879116586649822723601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (77072383026883477860041394962655372837257287463347060793366683023368878652522694202533248115921698468699068535481129083277390920155652547380556311521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31877640422296298473204742541028748412776470996296623119436734912492296695746338764983353726504595846286329578552849 : Int) * (126094816360452196188369 : Int) * (77072383026883477860041394962655372837257287463347060793366683023368878652522694202533248115921698468699068535481129083277390920155652547380556311521 : Int) = (4019605215053979552979660337084020535446877771635197111178437848318232235930437065040816334285731177376353346517309197269022540488825613281 : Int) * 11814508418013409690897221391158103897317884970710842082934809257871182949233317036268872461141706142241879116586649822723601 * 6523537019058053477875921 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06LogP5 * (q11EdgeEndpointPi082P06LogY ^ 2)) = N3.frac (4019605215053979552979660337084020535446877771635197111178437848318232235930437065040816334285731177376353346517309197269022540488825613281) (77072383026883477860041394962655372837257287463347060793366683023368878652522694202533248115921698468699068535481129083277390920155652547380556311521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77072383026883477860041394962655372837257287463347060793366683023368878652522694202533248115921698468699068535481129083277390920155652547380556311521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (77072383026883477860041394962655372837257287463347060793366683023368878652522694202533248115921698468699068535481129083277390920155652547380556311521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4019605215053979552979660337084020535446877771635197111178437848318232235930437065040816334285731177376353346517309197269022540488825613281 : Int) * 77072383026883477860041394962655372837257287463347060793366683023368878652522694202533248115921698468699068535481129083277390920155652547380556311521 = (4019605215053979552979660337084020535446877771635197111178437848318232235930437065040816334285731177376353346517309197269022540488825613281 : Int) * 77072383026883477860041394962655372837257287463347060793366683023368878652522694202533248115921698468699068535481129083277390920155652547380556311521 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P06LogP5 * (q11EdgeEndpointPi082P06LogY ^ 2)) = q11EdgeEndpointPi082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P06LogY ^ 2) 5 q11EdgeEndpointPi082P06LogP5 q11EdgeEndpointPi082P06LogP6 q11EdgeEndpointPi082P06LogP5_exact hBridge19
def q11EdgeEndpointPi082P06LogPositive : QI := ⟨((307722167081 : Rat) / 1099511627776), ((76930541779 : Rat) / 274877906944)⟩
theorem q11EdgeEndpointPi082P06LogPositive_exact : logPos q11EdgeEndpointPi082P06LogArgument q11EdgeEndpointPi082P06LogK = q11EdgeEndpointPi082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082P06LogArgument q11EdgeEndpointPi082P06LogK q11EdgeEndpointPi082P06LogDown q11EdgeEndpointPi082P06LogUp q11EdgeEndpointPi082P06LogY q11EdgeEndpointPi082P06LogH0 q11EdgeEndpointPi082P06LogP6 q11EdgeEndpointPi082P06LogPositive
    q11EdgeEndpointPi082P06LogDown_exact q11EdgeEndpointPi082P06LogUp_exact q11EdgeEndpointPi082P06LogY_exact q11EdgeEndpointPi082P06LogH0_exact q11EdgeEndpointPi082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P06LogDown = N3.frac (1454609947063) (1099511627776) := by simp only [q11EdgeEndpointPi082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P06LogUp = N3.frac (181826243383) (137438953472) := by simp only [q11EdgeEndpointPi082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P06LogY = N3.frac (355098319287) (2554121574839) := by simp only [q11EdgeEndpointPi082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P06LogH0 = N3.frac (4578237248486467714473230415422233950147729831066553070431054421693049056862738465509722037130036782448020004426846795261315532) (4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385) := by simp only [q11EdgeEndpointPi082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082P06LogP6 = N3.frac (4019605215053979552979660337084020535446877771635197111178437848318232235930437065040816334285731177376353346517309197269022540488825613281) (77072383026883477860041394962655372837257287463347060793366683023368878652522694202533248115921698468699068535481129083277390920155652547380556311521) := by simp only [q11EdgeEndpointPi082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1454609947063 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2554121574839 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2554121574839 ≤ (355098319287 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpointPi082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (355098319287 : Int) * (4578237248486467714473230415422233950147729831066553070431054421693049056862738465509722037130036782448020004426846795261315532 : Int) * (11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015 : Int) = (1625724352234684069972832325069924080148369808370285433950456761754431473102398922158747713143421870511781165012927596738335341381788265684 : Int) * 2554121574839 * 4548585740935162730995430235595870000467385713723674201929901564280405435454827058963515897539556864763123459885860181748586385 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogH0) = N3.frac (1625724352234684069972832325069924080148369808370285433950456761754431473102398922158747713143421870511781165012927596738335341381788265684) (11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1625724352234684069972832325069924080148369808370285433950456761754431473102398922158747713143421870511781165012927596738335341381788265684 : Int) * (11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015 : Int) = (3251448704469368139945664650139848160296739616740570867900913523508862946204797844317495426286843741023562330025855193476670682763576531368 : Int) * 1 * 11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogH0)) = N3.frac (3251448704469368139945664650139848160296739616740570867900913523508862946204797844317495426286843741023562330025855193476670682763576531368) (11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (77072383026883477860041394962655372837257287463347060793366683023368878652522694202533248115921698468699068535481129083277390920155652547380556311521 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (196852236313218242146038317331747742464320286709313326403575585208440646183202751976761434901095858122885359675415454762746294076470994591323328550629937599420119 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (355098319287 : Int) * (4019605215053979552979660337084020535446877771635197111178437848318232235930437065040816334285731177376353346517309197269022540488825613281 : Int) * (196852236313218242146038317331747742464320286709313326403575585208440646183202751976761434901095858122885359675415454762746294076470994591323328550629937599420119 : Int) = (1427355056062928330243940958594671570641780104179378295872420959891992906497842254443322984359319494712238751605334410803937034516900882680520125650647 : Int) * 2554121574839 * 77072383026883477860041394962655372837257287463347060793366683023368878652522694202533248115921698468699068535481129083277390920155652547380556311521 := by decide +kernel
  have hBridge31 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogP6) = N3.frac (1427355056062928330243940958594671570641780104179378295872420959891992906497842254443322984359319494712238751605334410803937034516900882680520125650647) (196852236313218242146038317331747742464320286709313326403575585208440646183202751976761434901095858122885359675415454762746294076470994591323328550629937599420119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2554121574839 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (355098319287 : Int) * (355098319287 : Int) * (6523537019058053477875921 : Int) = (126094816360452196188369 : Int) * 2554121574839 * 2554121574839 := by decide +kernel
  have hBridge36 : (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) = N3.frac (126094816360452196188369) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpointPi082P06LogY ^ 2) = (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogY) := pow_two q11EdgeEndpointPi082P06LogY
  have hBridge38 : (q11EdgeEndpointPi082P06LogY ^ 2) = N3.frac (126094816360452196188369) (6523537019058053477875921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6523537019058053477875921 - (126094816360452196188369 : Int) * 1) * (6523537019058053477875921 : Int) = (6397442202697601281687552 : Int) * 1 * 6523537019058053477875921 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpointPi082P06LogY ^ 2)) = N3.frac (6397442202697601281687552) (6523537019058053477875921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (196852236313218242146038317331747742464320286709313326403575585208440646183202751976761434901095858122885359675415454762746294076470994591323328550629937599420119 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6523537019058053477875921 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (193047238117370846106856138401338761355685390884533081785886217444062493476248706537518552996065858657741753536901287140499125200883802103471662760845395705724928 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6397442202697601281687552 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1427355056062928330243940958594671570641780104179378295872420959891992906497842254443322984359319494712238751605334410803937034516900882680520125650647 : Int) * 6523537019058053477875921 * (193047238117370846106856138401338761355685390884533081785886217444062493476248706537518552996065858657741753536901287140499125200883802103471662760845395705724928 : Int) = (1427355056062928330243940958594671570641780104179378295872420959891992906497842254443322984359319494712238751605334410803937034516900882680520125650647 : Int) * 196852236313218242146038317331747742464320286709313326403575585208440646183202751976761434901095858122885359675415454762746294076470994591323328550629937599420119 * (6397442202697601281687552 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P06LogY ^ 2))) = N3.frac (1427355056062928330243940958594671570641780104179378295872420959891992906497842254443322984359319494712238751605334410803937034516900882680520125650647) (193047238117370846106856138401338761355685390884533081785886217444062493476248706537518552996065858657741753536901287140499125200883802103471662760845395705724928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (193047238117370846106856138401338761355685390884533081785886217444062493476248706537518552996065858657741753536901287140499125200883802103471662760845395705724928 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (96523619058685423053428069200669380677842695442266540892943108722031246738124353268759276498032929328870876768450643570249562600441901051735831380422697852862464 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1427355056062928330243940958594671570641780104179378295872420959891992906497842254443322984359319494712238751605334410803937034516900882680520125650647 : Int) * (96523619058685423053428069200669380677842695442266540892943108722031246738124353268759276498032929328870876768450643570249562600441901051735831380422697852862464 : Int) = (1427355056062928330243940958594671570641780104179378295872420959891992906497842254443322984359319494712238751605334410803937034516900882680520125650647 : Int) * 1 * 193047238117370846106856138401338761355685390884533081785886217444062493476248706537518552996065858657741753536901287140499125200883802103471662760845395705724928 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P06LogY ^ 2)))) = N3.frac (1427355056062928330243940958594671570641780104179378295872420959891992906497842254443322984359319494712238751605334410803937034516900882680520125650647) (96523619058685423053428069200669380677842695442266540892943108722031246738124353268759276498032929328870876768450643570249562600441901051735831380422697852862464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeEndpointPi082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeEndpointPi082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeEndpointPi082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((181826243383 : Int) * 1099511627776 - (1454609947063 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeEndpointPi082P06LogUp - q11EdgeEndpointPi082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1454609947063 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1454609947063 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1454609947063 : Int) = (1 : Int) * 1099511627776 * (1454609947063 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpointPi082P06LogUp - q11EdgeEndpointPi082P06LogDown) / q11EdgeEndpointPi082P06LogDown) = N3.frac (1) (1454609947063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (96523619058685423053428069200669380677842695442266540892943108722031246738124353268759276498032929328870876768450643570249562600441901051735831380422697852862464 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((3251448704469368139945664650139848160296739616740570867900913523508862946204797844317495426286843741023562330025855193476670682763576531368 : Int) * 96523619058685423053428069200669380677842695442266540892943108722031246738124353268759276498032929328870876768450643570249562600441901051735831380422697852862464 - (1427355056062928330243940958594671570641780104179378295872420959891992906497842254443322984359319494712238751605334410803937034516900882680520125650647 : Int) * 11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015) * (5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 : Int) = (1485782511484265224655238850342742944151887306074908203909497517208180487886057873368107099434214296842324728433976803399288164662328005396335271597951111210866639 : Int) * 11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015 * 96523619058685423053428069200669380677842695442266540892943108722031246738124353268759276498032929328870876768450643570249562600441901051735831380422697852862464 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P06LogY ^ 2))))) = N3.frac (1485782511484265224655238850342742944151887306074908203909497517208180487886057873368107099434214296842324728433976803399288164662328005396335271597951111210866639) (5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpointPi082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1485782511484265224655238850342742944151887306074908203909497517208180487886057873368107099434214296842324728433976803399288164662328005396335271597951111210866639 : Int) * 1 + (0 : Int) * 5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520) * (5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 : Int) = (1485782511484265224655238850342742944151887306074908203909497517208180487886057873368107099434214296842324728433976803399288164662328005396335271597951111210866639 : Int) * 5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P06LogY ^ 2))))) + ((q11EdgeEndpointPi082P06LogK : Rat) * L2.lo)) = N3.frac (1485782511484265224655238850342742944151887306074908203909497517208180487886057873368107099434214296842324728433976803399288164662328005396335271597951111210866639) (5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (96523619058685423053428069200669380677842695442266540892943108722031246738124353268759276498032929328870876768450643570249562600441901051735831380422697852862464 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((3251448704469368139945664650139848160296739616740570867900913523508862946204797844317495426286843741023562330025855193476670682763576531368 : Int) * 96523619058685423053428069200669380677842695442266540892943108722031246738124353268759276498032929328870876768450643570249562600441901051735831380422697852862464 + (1427355056062928330243940958594671570641780104179378295872420959891992906497842254443322984359319494712238751605334410803937034516900882680520125650647 : Int) * 11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015) * (5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 : Int) = (1485782511641274280822160966669576449597301178845504015369229129754146793474177093082869747422979825121849872852323066075874949850761079193194368692808325032437809 : Int) * 11617640975927537503080788391452480281158074865193160767510556676444118720593298454084285935268145544726982238056259650595862222418233967015 * 96523619058685423053428069200669380677842695442266540892943108722031246738124353268759276498032929328870876768450643570249562600441901051735831380422697852862464 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P06LogY ^ 2))))) = N3.frac (1485782511641274280822160966669576449597301178845504015369229129754146793474177093082869747422979825121849872852323066075874949850761079193194368692808325032437809) (5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1454609947063 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (758399864032528323991220543719545133897335464189237107015981568530245510085262775683108601055973016155414031752112199480532277574900651120781532274749768843919360 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1485782511641274280822160966669576449597301178845504015369229129754146793474177093082869747422979825121849872852323066075874949850761079193194368692808325032437809 : Int) * 1454609947063 + (1 : Int) * 5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520) * (758399864032528323991220543719545133897335464189237107015981568530245510085262775683108601055973016155414031752112199480532277574900651120781532274749768843919360 : Int) = (212254644520703416906853984789181763993864222336251131054273345228557623299028604217143895840659452471455667602369566437536155186137001741089044400529184251238407 : Int) * 5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 * 1454609947063 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P06LogY ^ 2))))) + ((q11EdgeEndpointPi082P06LogUp - q11EdgeEndpointPi082P06LogDown) / q11EdgeEndpointPi082P06LogDown)) = N3.frac (212254644520703416906853984789181763993864222336251131054273345228557623299028604217143895840659452471455667602369566437536155186137001741089044400529184251238407) (758399864032528323991220543719545133897335464189237107015981568530245510085262775683108601055973016155414031752112199480532277574900651120781532274749768843919360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpointPi082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (758399864032528323991220543719545133897335464189237107015981568530245510085262775683108601055973016155414031752112199480532277574900651120781532274749768843919360 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (758399864032528323991220543719545133897335464189237107015981568530245510085262775683108601055973016155414031752112199480532277574900651120781532274749768843919360 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((212254644520703416906853984789181763993864222336251131054273345228557623299028604217143895840659452471455667602369566437536155186137001741089044400529184251238407 : Int) * 1 + (0 : Int) * 758399864032528323991220543719545133897335464189237107015981568530245510085262775683108601055973016155414031752112199480532277574900651120781532274749768843919360) * (758399864032528323991220543719545133897335464189237107015981568530245510085262775683108601055973016155414031752112199480532277574900651120781532274749768843919360 : Int) = (212254644520703416906853984789181763993864222336251131054273345228557623299028604217143895840659452471455667602369566437536155186137001741089044400529184251238407 : Int) * 758399864032528323991220543719545133897335464189237107015981568530245510085262775683108601055973016155414031752112199480532277574900651120781532274749768843919360 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P06LogY ^ 2))))) + ((q11EdgeEndpointPi082P06LogUp - q11EdgeEndpointPi082P06LogDown) / q11EdgeEndpointPi082P06LogDown)) + ((q11EdgeEndpointPi082P06LogK : Rat) * L2.hi)) = N3.frac (212254644520703416906853984789181763993864222336251131054273345228557623299028604217143895840659452471455667602369566437536155186137001741089044400529184251238407) (758399864032528323991220543719545133897335464189237107015981568530245510085262775683108601055973016155414031752112199480532277574900651120781532274749768843919360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 : Nat) := by decide +kernel
  have hInt113 : (307722167081 : Int) * 5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 ≤ (1485782511484265224655238850342742944151887306074908203909497517208180487886057873368107099434214296842324728433976803399288164662328005396335271597951111210866639 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1485782511484265224655238850342742944151887306074908203909497517208180487886057873368107099434214296842324728433976803399288164662328005396335271597951111210866639 : Int) * 1099511627776 < ((307722167081 : Int)+1) * 5308799048227698267938543806036815937281348249324659749111870979711718570596839429781760207391811113087898222264785396363725943024304557845470725923248381907435520 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P06LogY ^ 2))))) + ((q11EdgeEndpointPi082P06LogK : Rat) * L2.lo))) = N3.frac (307722167081) 1099511627776 := root129_rdn_cert (307722167081 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (758399864032528323991220543719545133897335464189237107015981568530245510085262775683108601055973016155414031752112199480532277574900651120781532274749768843919360 : Nat) := by decide +kernel
  have hInt117 : ((307722167116 : Int)-1) * 758399864032528323991220543719545133897335464189237107015981568530245510085262775683108601055973016155414031752112199480532277574900651120781532274749768843919360 < (212254644520703416906853984789181763993864222336251131054273345228557623299028604217143895840659452471455667602369566437536155186137001741089044400529184251238407 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (212254644520703416906853984789181763993864222336251131054273345228557623299028604217143895840659452471455667602369566437536155186137001741089044400529184251238407 : Int) * 1099511627776 ≤ (307722167116 : Int) * 758399864032528323991220543719545133897335464189237107015981568530245510085262775683108601055973016155414031752112199480532277574900651120781532274749768843919360 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P06LogY ^ 2))))) + ((q11EdgeEndpointPi082P06LogUp - q11EdgeEndpointPi082P06LogDown) / q11EdgeEndpointPi082P06LogDown)) + ((q11EdgeEndpointPi082P06LogK : Rat) * L2.hi))) = N3.frac (307722167116) 1099511627776 := root129_rup_cert (307722167116 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpointPi082P06LogPositive.lo = N3.frac (307722167081) (1099511627776) := by simp only [q11EdgeEndpointPi082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpointPi082P06LogPositive.hi = N3.frac (76930541779) (274877906944) := by simp only [q11EdgeEndpointPi082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (307722167081 : Int) * 1099511627776 = (307722167081 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P06LogY ^ 2))))) + ((q11EdgeEndpointPi082P06LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (307722167116 : Int) * 274877906944 = (76930541779 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P06LogY * q11EdgeEndpointPi082P06LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P06LogY ^ 2))))) + ((q11EdgeEndpointPi082P06LogUp - q11EdgeEndpointPi082P06LogDown) / q11EdgeEndpointPi082P06LogDown)) + ((q11EdgeEndpointPi082P06LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpointPi082P06LogValue : QI := ⟨((307722167081 : Rat) / 1099511627776), ((76930541779 : Rat) / 274877906944)⟩
theorem q11EdgeEndpointPi082P06LogValue_exact : logI q11EdgeEndpointPi082P06LogArgument = q11EdgeEndpointPi082P06LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082P06LogArgument q11EdgeEndpointPi082P06LogK q11EdgeEndpointPi082P06LogPositive q11EdgeEndpointPi082P06LogValue q11EdgeEndpointPi082P06LogK_exact q11EdgeEndpointPi082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P06LogArgument = N3.frac (33074001) (25000000) := by simp only [q11EdgeEndpointPi082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (33074001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P06LogPositive.lo = N3.frac (307722167081) (1099511627776) := by simp only [q11EdgeEndpointPi082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P06LogPositive.hi = N3.frac (76930541779) (274877906944) := by simp only [q11EdgeEndpointPi082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P06LogValue.lo = N3.frac (307722167081) (1099511627776) := by simp only [q11EdgeEndpointPi082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P06LogValue.hi = N3.frac (76930541779) (274877906944) := by simp only [q11EdgeEndpointPi082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (307722167081 : Int) * 1099511627776 = (307722167081 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P06LogPositive.lo = q11EdgeEndpointPi082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (76930541779 : Int) * 274877906944 = (76930541779 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P06LogPositive.hi = q11EdgeEndpointPi082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082P06AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082P06AtanArgument = q11EdgeEndpointPi082P06AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P06AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P06AtanArgument = q11EdgeEndpointPi082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P06AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082P06AtanMagnitude = q11EdgeEndpointPi082P06AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P06AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P06AtanMagnitude = q11EdgeEndpointPi082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P06AtanIndex_exact : atIdx q11EdgeEndpointPi082P06AtanReduced = q11EdgeEndpointPi082P06AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082P06AtanIndex]
theorem q11EdgeEndpointPi082P06AtanRatio_exact : (q11EdgeEndpointPi082P06AtanReduced - (q11EdgeEndpointPi082P06AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082P06AtanReduced * ((q11EdgeEndpointPi082P06AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082P06AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P06AtanReduced - ((q11EdgeEndpointPi082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P06AtanReduced * ((q11EdgeEndpointPi082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082P06AtanReduced * ((q11EdgeEndpointPi082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P06AtanReduced - ((q11EdgeEndpointPi082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P06AtanReduced * ((q11EdgeEndpointPi082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082P06AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P06AtanReduced - ((q11EdgeEndpointPi082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P06AtanReduced * ((q11EdgeEndpointPi082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082P06AtanDown_exact : rdn q11EdgeEndpointPi082P06AtanRatio = q11EdgeEndpointPi082P06AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082P06AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082P06AtanRatio) = q11EdgeEndpointPi082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082P06AtanUp_exact : rup q11EdgeEndpointPi082P06AtanRatio = q11EdgeEndpointPi082P06AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082P06AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P06AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082P06AtanRatio) = q11EdgeEndpointPi082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082P06AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082P06AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082P06AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082P06AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P06AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P06AtanH6_exact : hsum (-q11EdgeEndpointPi082P06AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082P06AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082P06AtanH5_exact : hsum (-q11EdgeEndpointPi082P06AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082P06AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH6)) = q11EdgeEndpointPi082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P06AtanDown ^ 2) 5 0 q11EdgeEndpointPi082P06AtanH6 q11EdgeEndpointPi082P06AtanH5 q11EdgeEndpointPi082P06AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082P06AtanH4_exact : hsum (-q11EdgeEndpointPi082P06AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082P06AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P06AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH5)) = q11EdgeEndpointPi082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P06AtanDown ^ 2) 4 1 q11EdgeEndpointPi082P06AtanH5 q11EdgeEndpointPi082P06AtanH4 q11EdgeEndpointPi082P06AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082P06AtanH3_exact : hsum (-q11EdgeEndpointPi082P06AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082P06AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P06AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P06AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH4)) = q11EdgeEndpointPi082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P06AtanDown ^ 2) 3 2 q11EdgeEndpointPi082P06AtanH4 q11EdgeEndpointPi082P06AtanH3 q11EdgeEndpointPi082P06AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082P06AtanH2_exact : hsum (-q11EdgeEndpointPi082P06AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082P06AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P06AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P06AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH3)) = q11EdgeEndpointPi082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P06AtanDown ^ 2) 2 3 q11EdgeEndpointPi082P06AtanH3 q11EdgeEndpointPi082P06AtanH2 q11EdgeEndpointPi082P06AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082P06AtanH1_exact : hsum (-q11EdgeEndpointPi082P06AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082P06AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P06AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P06AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH2)) = q11EdgeEndpointPi082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P06AtanDown ^ 2) 1 4 q11EdgeEndpointPi082P06AtanH2 q11EdgeEndpointPi082P06AtanH1 q11EdgeEndpointPi082P06AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082P06AtanH0_exact : hsum (-q11EdgeEndpointPi082P06AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082P06AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P06AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P06AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P06AtanDown ^ 2)) * q11EdgeEndpointPi082P06AtanH1)) = q11EdgeEndpointPi082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P06AtanDown ^ 2) 0 5 q11EdgeEndpointPi082P06AtanH1 q11EdgeEndpointPi082P06AtanH0 q11EdgeEndpointPi082P06AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082P06AtanP0_exact : (q11EdgeEndpointPi082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P06AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P06AtanP1_exact : (q11EdgeEndpointPi082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P06AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06AtanP0 * (q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P06AtanP0 * (q11EdgeEndpointPi082P06AtanDown ^ 2)) = q11EdgeEndpointPi082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P06AtanDown ^ 2) 0 q11EdgeEndpointPi082P06AtanP0 q11EdgeEndpointPi082P06AtanP1 q11EdgeEndpointPi082P06AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082P06AtanP2_exact : (q11EdgeEndpointPi082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P06AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P06AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06AtanP1 * (q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P06AtanP1 * (q11EdgeEndpointPi082P06AtanDown ^ 2)) = q11EdgeEndpointPi082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P06AtanDown ^ 2) 1 q11EdgeEndpointPi082P06AtanP1 q11EdgeEndpointPi082P06AtanP2 q11EdgeEndpointPi082P06AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082P06AtanP3_exact : (q11EdgeEndpointPi082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P06AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P06AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06AtanP2 * (q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P06AtanP2 * (q11EdgeEndpointPi082P06AtanDown ^ 2)) = q11EdgeEndpointPi082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P06AtanDown ^ 2) 2 q11EdgeEndpointPi082P06AtanP2 q11EdgeEndpointPi082P06AtanP3 q11EdgeEndpointPi082P06AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082P06AtanP4_exact : (q11EdgeEndpointPi082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P06AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P06AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06AtanP3 * (q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P06AtanP3 * (q11EdgeEndpointPi082P06AtanDown ^ 2)) = q11EdgeEndpointPi082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P06AtanDown ^ 2) 3 q11EdgeEndpointPi082P06AtanP3 q11EdgeEndpointPi082P06AtanP4 q11EdgeEndpointPi082P06AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082P06AtanP5_exact : (q11EdgeEndpointPi082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P06AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P06AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06AtanP4 * (q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P06AtanP4 * (q11EdgeEndpointPi082P06AtanDown ^ 2)) = q11EdgeEndpointPi082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P06AtanDown ^ 2) 4 q11EdgeEndpointPi082P06AtanP4 q11EdgeEndpointPi082P06AtanP5 q11EdgeEndpointPi082P06AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082P06AtanP6_exact : (q11EdgeEndpointPi082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P06AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082P06AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P06AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanDown) := pow_two q11EdgeEndpointPi082P06AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P06AtanP5 * (q11EdgeEndpointPi082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P06AtanP5 * (q11EdgeEndpointPi082P06AtanDown ^ 2)) = q11EdgeEndpointPi082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P06AtanDown ^ 2) 5 q11EdgeEndpointPi082P06AtanP5 q11EdgeEndpointPi082P06AtanP6 q11EdgeEndpointPi082P06AtanP5_exact hBridge19
def q11EdgeEndpointPi082P06AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P06AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P06AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P06AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082P06AtanSeries_exact : atser q11EdgeEndpointPi082P06AtanRatio = q11EdgeEndpointPi082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082P06AtanRatio q11EdgeEndpointPi082P06AtanDown q11EdgeEndpointPi082P06AtanUp q11EdgeEndpointPi082P06AtanH0 q11EdgeEndpointPi082P06AtanP6 q11EdgeEndpointPi082P06AtanSeries
    q11EdgeEndpointPi082P06AtanDown_exact q11EdgeEndpointPi082P06AtanUp_exact q11EdgeEndpointPi082P06AtanH0_exact q11EdgeEndpointPi082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P06AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P06AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P06AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanH0) - ((q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanH0) + ((q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P06AtanUp - q11EdgeEndpointPi082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanH0) + ((q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P06AtanUp - q11EdgeEndpointPi082P06AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082P06AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082P06AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanH0) - ((q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanH0) + ((q11EdgeEndpointPi082P06AtanDown * q11EdgeEndpointPi082P06AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P06AtanUp - q11EdgeEndpointPi082P06AtanDown)) = q11EdgeEndpointPi082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082P06AtanShifted_exact : atanS q11EdgeEndpointPi082P06AtanReduced = q11EdgeEndpointPi082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082P06AtanReduced q11EdgeEndpointPi082P06AtanRatio q11EdgeEndpointPi082P06AtanIndex q11EdgeEndpointPi082P06AtanSeries q11EdgeEndpointPi082P06AtanShifted
    q11EdgeEndpointPi082P06AtanIndex_exact q11EdgeEndpointPi082P06AtanRatio_exact q11EdgeEndpointPi082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P06AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P06AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082P06AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082P06AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082P06AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082P06AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082P06AtanSeries.lo) = q11EdgeEndpointPi082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082P06AtanSeries.hi) = q11EdgeEndpointPi082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082P06AtanPositive_exact : atanP q11EdgeEndpointPi082P06AtanMagnitude = q11EdgeEndpointPi082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082P06AtanMagnitude q11EdgeEndpointPi082P06AtanReduced q11EdgeEndpointPi082P06AtanShifted q11EdgeEndpointPi082P06AtanPositive
    q11EdgeEndpointPi082P06AtanReduced_exact q11EdgeEndpointPi082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P06AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P06AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P06AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P06AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P06AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P06AtanShifted.lo = q11EdgeEndpointPi082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P06AtanShifted.hi = q11EdgeEndpointPi082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082P06AtanValue_exact : atanI q11EdgeEndpointPi082P06AtanArgument = q11EdgeEndpointPi082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082P06AtanArgument q11EdgeEndpointPi082P06AtanMagnitude q11EdgeEndpointPi082P06AtanPositive q11EdgeEndpointPi082P06AtanValue
    q11EdgeEndpointPi082P06AtanMagnitude_exact q11EdgeEndpointPi082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P06AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P06AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P06AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082P06AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082P06AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082P06AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082P06AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082P06AtanPositive.lo) = q11EdgeEndpointPi082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082P06AtanPositive.hi) = q11EdgeEndpointPi082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082P06 : EV := ⟨⟨((1087687255959 : Rat) / 1099511627776), ((271921813995 : Rat) / 274877906944)⟩, ⟨((307722167081 : Rat) / 2199023255552), ((76930541779 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082P06AtU_exact : edge q11EdgeEndpointPi082P06U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P06 := by
  refine q11Edge082_exact q11EdgeEndpointPi082P06U q11EdgeEndpointPi082Y q11EdgeEndpointPi082P06LogArgument q11EdgeEndpointPi082P06AtanArgument q11EdgeEndpointPi082P06LogValue q11EdgeEndpointPi082P06AtanValue q11EdgeEndpointPi082P06
    q11EdgeEndpointPi082P06LogArgument_exact q11EdgeEndpointPi082P06AtanArgument_exact q11EdgeEndpointPi082P06LogValue_exact q11EdgeEndpointPi082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P06U = N3.frac (-5751) (5000) := by simp only [q11EdgeEndpointPi082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-5751 : Int) * 1 < (0 : Int) * 5000 := by decide +kernel
  have hBridge19 : q11EdgeEndpointPi082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082P06LogValue.lo = N3.frac (307722167081) (1099511627776) := by simp only [q11EdgeEndpointPi082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082P06LogValue.hi = N3.frac (76930541779) (274877906944) := by simp only [q11EdgeEndpointPi082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (307722167081 : Int) * (2199023255552 : Int) = (307722167081 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.lo) = N3.frac (307722167081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (76930541779 : Int) * (549755813888 : Int) = (76930541779 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.hi) = N3.frac (76930541779) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082P06AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082P06AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((76930541779 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-472825272109 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.hi) - (1 : Rat)) = N3.frac (-472825272109) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-5751 : Int) * (-472825272109 : Int) * (2748779069440000 : Int) = (2719218139898859 : Int) * 5000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.hi) - (1 : Rat))) = N3.frac (2719218139898859) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P06AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2719218139898859 : Int) * 1 + (0 : Int) * 2748779069440000) * (2748779069440000 : Int) = (2719218139898859 : Int) * 2748779069440000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P06AtanValue.lo)) = N3.frac (2719218139898859) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((307722167081 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1891301088471 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1891301088471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-5751 : Int) * (-1891301088471 : Int) * (10995116277760000 : Int) = (10876872559796721 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.lo) - (1 : Rat))) = N3.frac (10876872559796721) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P06AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10876872559796721 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (10876872559796721 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P06AtanValue.hi)) = N3.frac (10876872559796721) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748779069440000 : Nat) := by decide +kernel
  have hInt79 : (1087687255959 : Int) * 2748779069440000 ≤ (2719218139898859 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2719218139898859 : Int) * 1099511627776 < ((1087687255959 : Int)+1) * 2748779069440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P06AtanValue.lo))) = N3.frac (1087687255959) 1099511627776 := root129_rdn_cert (1087687255959 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt83 : ((1087687255980 : Int)-1) * 10995116277760000 < (10876872559796721 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10876872559796721 : Int) * 1099511627776 ≤ (1087687255980 : Int) * 10995116277760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P06AtanValue.hi))) = N3.frac (1087687255980) 1099511627776 := root129_rup_cert (1087687255980 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082P06.g.lo = N3.frac (1087687255959) (1099511627776) := by simp only [q11EdgeEndpointPi082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1087687255959 : Int) * 1099511627776 = (1087687255959 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P06AtanValue.lo))) = q11EdgeEndpointPi082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082P06.g.hi = N3.frac (271921813995) (274877906944) := by simp only [q11EdgeEndpointPi082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1087687255980 : Int) * 274877906944 = (271921813995 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P06AtanValue.hi))) = q11EdgeEndpointPi082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082P06.l.lo = N3.frac (307722167081) (2199023255552) := by simp only [q11EdgeEndpointPi082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (307722167081 : Int) * 2199023255552 = (307722167081 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.lo) = q11EdgeEndpointPi082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082P06.l.hi = N3.frac (76930541779) (549755813888) := by simp only [q11EdgeEndpointPi082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (76930541779 : Int) * 549755813888 = (76930541779 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P06LogValue.hi) = q11EdgeEndpointPi082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082P06.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082P06AtanValue.lo = q11EdgeEndpointPi082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082P06.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082P06AtanValue.hi = q11EdgeEndpointPi082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082P06_exact : edge (q11EdgeEndpointPi082X - pinnedEdge 6) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P06 := by
  rw [q11EdgeEndpointPi082P06U_exact]
  exact q11EdgeEndpointPi082P06AtU_exact

end Li2Lean.P0.Q11Data
end
