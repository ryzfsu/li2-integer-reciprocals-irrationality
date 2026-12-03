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

def q11EdgeEndpointPi082P05U : Rat := ((-2563 : Rat) / 2500)
def q11EdgeEndpointPi082P05LogArgument : Rat := ((6568969 : Rat) / 6250000)
def q11EdgeEndpointPi082P05AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P05U_exact : q11EdgeEndpointPi082X - pinnedEdge 5 = q11EdgeEndpointPi082P05U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 32 - (28 : Int) * 5000) * (2500 : Int) = (-2563 : Int) * 5000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X - pinnedEdge 5) = N3.frac (-2563) (2500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082P05U = N3.frac (-2563) (2500) := by simp only [q11EdgeEndpointPi082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2563 : Int) * 2500 = (-2563 : Int) * 2500 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X - pinnedEdge 5) = q11EdgeEndpointPi082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082P05LogArgument_exact : q11EdgeEndpointPi082P05U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082P05LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082P05U = N3.frac (-2563) (2500) := by simp only [q11EdgeEndpointPi082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2563 : Int) * (-2563 : Int) * (6250000 : Int) = (6568969 : Int) * 2500 * 2500 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05U * q11EdgeEndpointPi082P05U) = N3.frac (6568969) (6250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05U ^ 2) = (q11EdgeEndpointPi082P05U * q11EdgeEndpointPi082P05U) := pow_two q11EdgeEndpointPi082P05U
  have hBridge8 : (q11EdgeEndpointPi082P05U ^ 2) = N3.frac (6568969) (6250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpointPi082Y ^ 2) = (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082Y) := pow_two q11EdgeEndpointPi082Y
  have hBridge16 : (q11EdgeEndpointPi082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((6568969 : Int) * 1 + (0 : Int) * 6250000) * (6250000 : Int) = (6568969 : Int) * 6250000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082P05U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (6568969) (6250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082P05LogArgument = N3.frac (6568969) (6250000) := by simp only [q11EdgeEndpointPi082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6568969 : Int) * 6250000 = (6568969 : Int) * 6250000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082P05U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082P05AtanArgument_exact : q11EdgeEndpointPi082P05U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P05AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082P05U = N3.frac (-2563) (2500) := by simp only [q11EdgeEndpointPi082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082P05U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082P05U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082P05AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082P05U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082P05AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082P05LogK : Int := 0
def q11EdgeEndpointPi082P05LogDown : Rat := ((18056644495 : Rat) / 17179869184)
def q11EdgeEndpointPi082P05LogUp : Rat := ((1155625247681 : Rat) / 1099511627776)
def q11EdgeEndpointPi082P05LogY : Rat := ((876775311 : Rat) / 35236513679)
theorem q11EdgeEndpointPi082P05LogK_exact : logRed q11EdgeEndpointPi082P05LogArgument = q11EdgeEndpointPi082P05LogK := by
  have hBridge1 : q11EdgeEndpointPi082P05LogArgument = N3.frac (6568969) (6250000) := by simp only [q11EdgeEndpointPi082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3037129 : Int) * 6568969 + (-3192129 : Int) * 6250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082P05LogArgument.num = (6568969 : Int) ∧ q11EdgeEndpointPi082P05LogArgument.den = (6250000 : Nat) := N3.canonical hInt2 (3037129) (-3192129) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 22 ≤ 6568969 := by decide +kernel
  have hInt6 : (6568969 : Nat) < 2 ^ (22 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6568969 = 22 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 22 ≤ 6250000 := by decide +kernel
  have hInt9 : (6250000 : Nat) < 2 ^ (22 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 6250000 = 22 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6568969 : Int) * 1 * (6250000 : Int) = (6568969 : Int) * 6250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P05LogArgument / pow2z (0 : Int)) = N3.frac (6568969) (6250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (6568969 : Int) * 3 ≤ (4 : Int) * 6250000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpointPi082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (6250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 6250000 ≤ (6568969 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (22 : Int) - 22 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6568969 : Int) - (Nat.log2 6250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpointPi082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeEndpointPi082P05LogDown_exact : rdn (q11EdgeEndpointPi082P05LogArgument / pow2z q11EdgeEndpointPi082P05LogK) = q11EdgeEndpointPi082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeEndpointPi082P05LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P05LogArgument = N3.frac (6568969) (6250000) := by simp only [q11EdgeEndpointPi082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6568969 : Int) * 1 * (6250000 : Int) = (6568969 : Int) * 6250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05LogArgument / pow2z q11EdgeEndpointPi082P05LogK) = N3.frac (6568969) (6250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250000 : Nat) := by decide +kernel
  have hInt17 : (1155625247680 : Int) * 6250000 ≤ (6568969 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6568969 : Int) * 1099511627776 < ((1155625247680 : Int)+1) * 6250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpointPi082P05LogArgument / pow2z q11EdgeEndpointPi082P05LogK)) = N3.frac (1155625247680) 1099511627776 := root129_rdn_cert (1155625247680 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082P05LogDown = N3.frac (18056644495) (17179869184) := by simp only [q11EdgeEndpointPi082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155625247680 : Int) * 17179869184 = (18056644495 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpointPi082P05LogArgument / pow2z q11EdgeEndpointPi082P05LogK)) = q11EdgeEndpointPi082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082P05LogUp_exact : rup (q11EdgeEndpointPi082P05LogArgument / pow2z q11EdgeEndpointPi082P05LogK) = q11EdgeEndpointPi082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeEndpointPi082P05LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P05LogArgument = N3.frac (6568969) (6250000) := by simp only [q11EdgeEndpointPi082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6568969 : Int) * 1 * (6250000 : Int) = (6568969 : Int) * 6250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05LogArgument / pow2z q11EdgeEndpointPi082P05LogK) = N3.frac (6568969) (6250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250000 : Nat) := by decide +kernel
  have hInt17 : ((1155625247681 : Int)-1) * 6250000 < (6568969 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6568969 : Int) * 1099511627776 ≤ (1155625247681 : Int) * 6250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpointPi082P05LogArgument / pow2z q11EdgeEndpointPi082P05LogK)) = N3.frac (1155625247681) 1099511627776 := root129_rup_cert (1155625247681 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082P05LogUp = N3.frac (1155625247681) (1099511627776) := by simp only [q11EdgeEndpointPi082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155625247681 : Int) * 1099511627776 = (1155625247681 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpointPi082P05LogArgument / pow2z q11EdgeEndpointPi082P05LogK)) = q11EdgeEndpointPi082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082P05LogY_exact : logCoordinate q11EdgeEndpointPi082P05LogDown = q11EdgeEndpointPi082P05LogY := by
  have hBridge1 : q11EdgeEndpointPi082P05LogDown = N3.frac (18056644495) (17179869184) := by simp only [q11EdgeEndpointPi082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((18056644495 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (876775311 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082P05LogDown - (1 : Rat)) = N3.frac (876775311) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((18056644495 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (35236513679 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082P05LogDown + (1 : Rat)) = N3.frac (35236513679) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (876775311 : Int) * 17179869184 * (35236513679 : Int) = (876775311 : Int) * 17179869184 * (35236513679 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082P05LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P05LogDown + (1 : Rat))) = N3.frac (876775311) (35236513679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082P05LogDown = ((q11EdgeEndpointPi082P05LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082P05LogDown = N3.frac (876775311) (35236513679) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (876775311 : Int) * 35236513679 = (876775311 : Int) * 35236513679 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082P05LogDown = q11EdgeEndpointPi082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082P05LogH0 : Rat := ((1136265207705683680773960881480150603263225086024275376544390176931051448202788372724845610879500056084136332 : Rat) / 1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385)
def q11EdgeEndpointPi082P05LogH1 : Rat := ((915304431887417181224607446601601784578882586862819231363259903948969556583893046066721 : Rat) / 2744893156151633954790364552427321524037914694172719958481592512849996885239027321053955)
def q11EdgeEndpointPi082P05LogH2 : Rat := ((147448525796744794716133439711387424541347641948881260203879039072 : Rat) / 736916574452173167704654880896686646583773004354073593528650359585)
def q11EdgeEndpointPi082P05LogH3 : Rat := ((16965771271683578441445419694731675979739511 : Rat) / 118703207770100808543734694756027094207239437)
def q11EdgeEndpointPi082P05LogH4 : Rat := ((13664649473267707585940 : Rat) / 122919577728785057389059)
def q11EdgeEndpointPi082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P05LogP1 : Rat := ((768734945979146721 : Rat) / 1241611896250354115041)
def q11EdgeEndpointPi082P05LogP2 : Rat := ((590953417169561627388458991245051841 : Rat) / 1541600100910400110957593438389962262431681)
def q11EdgeEndpointPi082P05LogP3 : Rat := ((454286543224035113989898884734353823033843962590163361 : Rat) / 1914069024551099136895207482848536744373436374945645697477013921)
def q11EdgeEndpointPi082P05LogP4 : Rat := ((349225941264381935223332399963895545869661273597733876855155266777489281 : Rat) / 2376530871126955805013302642794217769729796272011012951066313863939391242631192485761)
def q11EdgeEndpointPi082P05LogP5 : Rat := ((268462185092391312710060161168523566557567878452567833372789555525996621078683411103797601 : Rat) / 2950729001397445536879378838465962597280556682197865386422539243107070434561606507595865719971224148431201)
def q11EdgeEndpointPi082P05LogP6 : Rat := ((206376263354443123940355934831517130189727160982069264418358891540892722491434554493562583075245356666816321 : Rat) / 3663660230745996150472214612633433569740524982161540730956347274445634962365744762556767536339306287168313040833038154827794241)
theorem q11EdgeEndpointPi082P05LogH6_exact : hsum (q11EdgeEndpointPi082P05LogY ^ 2) 6 0 = q11EdgeEndpointPi082P05LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge8 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082P05LogH5_exact : hsum (q11EdgeEndpointPi082P05LogY ^ 2) 5 1 = q11EdgeEndpointPi082P05LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge8 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (768734945979146721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1241611896250354115041 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH6)) = q11EdgeEndpointPi082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P05LogY ^ 2) 5 0 q11EdgeEndpointPi082P05LogH6 q11EdgeEndpointPi082P05LogH5 q11EdgeEndpointPi082P05LogH6_exact hBridge32
theorem q11EdgeEndpointPi082P05LogH4_exact : hsum (q11EdgeEndpointPi082P05LogY ^ 2) 4 2 = q11EdgeEndpointPi082P05LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge8 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P05LogH4 = N3.frac (13664649473267707585940) (122919577728785057389059) := by simp only [q11EdgeEndpointPi082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13657730858753895265451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (768734945979146721 : Int) * (1 : Int) * (13657730858753895265451 : Int) = (768734945979146721 : Int) * 1241611896250354115041 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH5) = N3.frac (768734945979146721) (13657730858753895265451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13657730858753895265451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (122919577728785057389059 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13657730858753895265451 + (768734945979146721 : Int) * 9) * (122919577728785057389059 : Int) = (13664649473267707585940 : Int) * 9 * 13657730858753895265451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH5)) = N3.frac (13664649473267707585940) (122919577728785057389059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122919577728785057389059 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (122919577728785057389059 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13664649473267707585940 : Int) * 122919577728785057389059 = (13664649473267707585940 : Int) * 122919577728785057389059 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH5)) = q11EdgeEndpointPi082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P05LogY ^ 2) 4 1 q11EdgeEndpointPi082P05LogH5 q11EdgeEndpointPi082P05LogH4 q11EdgeEndpointPi082P05LogH5_exact hBridge32
theorem q11EdgeEndpointPi082P05LogH3_exact : hsum (q11EdgeEndpointPi082P05LogY ^ 2) 3 3 = q11EdgeEndpointPi082P05LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge8 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P05LogH3 = N3.frac (16965771271683578441445419694731675979739511) (118703207770100808543734694756027094207239437) := by simp only [q11EdgeEndpointPi082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P05LogH4 = N3.frac (13664649473267707585940) (122919577728785057389059) := by simp only [q11EdgeEndpointPi082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (122919577728785057389059 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16957601110014401220533527822289584886748491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (768734945979146721 : Int) * (13664649473267707585940 : Int) * (16957601110014401220533527822289584886748491 : Int) = (1167165952739602987413124634584441855860 : Int) * 1241611896250354115041 * 122919577728785057389059 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH4) = N3.frac (1167165952739602987413124634584441855860) (16957601110014401220533527822289584886748491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16957601110014401220533527822289584886748491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (118703207770100808543734694756027094207239437 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16957601110014401220533527822289584886748491 + (1167165952739602987413124634584441855860 : Int) * 7) * (118703207770100808543734694756027094207239437 : Int) = (16965771271683578441445419694731675979739511 : Int) * 7 * 16957601110014401220533527822289584886748491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH4)) = N3.frac (16965771271683578441445419694731675979739511) (118703207770100808543734694756027094207239437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118703207770100808543734694756027094207239437 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (118703207770100808543734694756027094207239437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16965771271683578441445419694731675979739511 : Int) * 118703207770100808543734694756027094207239437 = (16965771271683578441445419694731675979739511 : Int) * 118703207770100808543734694756027094207239437 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH4)) = q11EdgeEndpointPi082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P05LogY ^ 2) 3 2 q11EdgeEndpointPi082P05LogH4 q11EdgeEndpointPi082P05LogH3 q11EdgeEndpointPi082P05LogH4_exact hBridge32
theorem q11EdgeEndpointPi082P05LogH2_exact : hsum (q11EdgeEndpointPi082P05LogY ^ 2) 2 4 = q11EdgeEndpointPi082P05LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge8 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P05LogH2 = N3.frac (147448525796744794716133439711387424541347641948881260203879039072) (736916574452173167704654880896686646583773004354073593528650359585) := by simp only [q11EdgeEndpointPi082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P05LogH3 = N3.frac (16965771271683578441445419694731675979739511) (118703207770100808543734694756027094207239437) := by simp only [q11EdgeEndpointPi082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (118703207770100808543734694756027094207239437 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (147383314890434633540930976179337329316754600870814718705730071917 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (768734945979146721 : Int) * (16965771271683578441445419694731675979739511 : Int) * (147383314890434633540930976179337329316754600870814718705730071917 : Int) = (13042181262032235040492706410019044918608215613308299629793431 : Int) * 1241611896250354115041 * 118703207770100808543734694756027094207239437 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH3) = N3.frac (13042181262032235040492706410019044918608215613308299629793431) (147383314890434633540930976179337329316754600870814718705730071917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (147383314890434633540930976179337329316754600870814718705730071917 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (736916574452173167704654880896686646583773004354073593528650359585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 147383314890434633540930976179337329316754600870814718705730071917 + (13042181262032235040492706410019044918608215613308299629793431 : Int) * 5) * (736916574452173167704654880896686646583773004354073593528650359585 : Int) = (147448525796744794716133439711387424541347641948881260203879039072 : Int) * 5 * 147383314890434633540930976179337329316754600870814718705730071917 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH3)) = N3.frac (147448525796744794716133439711387424541347641948881260203879039072) (736916574452173167704654880896686646583773004354073593528650359585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (736916574452173167704654880896686646583773004354073593528650359585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (736916574452173167704654880896686646583773004354073593528650359585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (147448525796744794716133439711387424541347641948881260203879039072 : Int) * 736916574452173167704654880896686646583773004354073593528650359585 = (147448525796744794716133439711387424541347641948881260203879039072 : Int) * 736916574452173167704654880896686646583773004354073593528650359585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH3)) = q11EdgeEndpointPi082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P05LogY ^ 2) 2 3 q11EdgeEndpointPi082P05LogH3 q11EdgeEndpointPi082P05LogH2 q11EdgeEndpointPi082P05LogH3_exact hBridge32
theorem q11EdgeEndpointPi082P05LogH1_exact : hsum (q11EdgeEndpointPi082P05LogY ^ 2) 1 5 = q11EdgeEndpointPi082P05LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge8 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P05LogH1 = N3.frac (915304431887417181224607446601601784578882586862819231363259903948969556583893046066721) (2744893156151633954790364552427321524037914694172719958481592512849996885239027321053955) := by simp only [q11EdgeEndpointPi082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P05LogH2 = N3.frac (147448525796744794716133439711387424541347641948881260203879039072) (736916574452173167704654880896686646583773004354073593528650359585) := by simp only [q11EdgeEndpointPi082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (736916574452173167704654880896686646583773004354073593528650359585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (914964385383877984930121517475773841345971564724239986160530837616665628413009107017985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (768734945979146721 : Int) * (147448525796744794716133439711387424541347641948881260203879039072 : Int) * (914964385383877984930121517475773841345971564724239986160530837616665628413009107017985 : Int) = (113348834513065431495309708609314410970340712859748400909688777434642723627979682912 : Int) * 1241611896250354115041 * 736916574452173167704654880896686646583773004354073593528650359585 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH2) = N3.frac (113348834513065431495309708609314410970340712859748400909688777434642723627979682912) (914964385383877984930121517475773841345971564724239986160530837616665628413009107017985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (914964385383877984930121517475773841345971564724239986160530837616665628413009107017985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2744893156151633954790364552427321524037914694172719958481592512849996885239027321053955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 914964385383877984930121517475773841345971564724239986160530837616665628413009107017985 + (113348834513065431495309708609314410970340712859748400909688777434642723627979682912 : Int) * 3) * (2744893156151633954790364552427321524037914694172719958481592512849996885239027321053955 : Int) = (915304431887417181224607446601601784578882586862819231363259903948969556583893046066721 : Int) * 3 * 914964385383877984930121517475773841345971564724239986160530837616665628413009107017985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH2)) = N3.frac (915304431887417181224607446601601784578882586862819231363259903948969556583893046066721) (2744893156151633954790364552427321524037914694172719958481592512849996885239027321053955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2744893156151633954790364552427321524037914694172719958481592512849996885239027321053955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2744893156151633954790364552427321524037914694172719958481592512849996885239027321053955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (915304431887417181224607446601601784578882586862819231363259903948969556583893046066721 : Int) * 2744893156151633954790364552427321524037914694172719958481592512849996885239027321053955 = (915304431887417181224607446601601784578882586862819231363259903948969556583893046066721 : Int) * 2744893156151633954790364552427321524037914694172719958481592512849996885239027321053955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH2)) = q11EdgeEndpointPi082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P05LogY ^ 2) 1 4 q11EdgeEndpointPi082P05LogH2 q11EdgeEndpointPi082P05LogH1 q11EdgeEndpointPi082P05LogH2_exact hBridge32
theorem q11EdgeEndpointPi082P05LogH0_exact : hsum (q11EdgeEndpointPi082P05LogY ^ 2) 0 6 = q11EdgeEndpointPi082P05LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge8 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P05LogH0 = N3.frac (1136265207705683680773960881480150603263225086024275376544390176931051448202788372724845610879500056084136332) (1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385) := by simp only [q11EdgeEndpointPi082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P05LogH1 = N3.frac (915304431887417181224607446601601784578882586862819231363259903948969556583893046066721) (2744893156151633954790364552427321524037914694172719958481592512849996885239027321053955) := by simp only [q11EdgeEndpointPi082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2744893156151633954790364552427321524037914694172719958481592512849996885239027321053955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (768734945979146721 : Int) * (915304431887417181224607446601601784578882586862819231363259903948969556583893046066721 : Int) * (1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 : Int) = (234542167667149075400028670755003310210763378097202771712568334829330896569867300437308690578758938123947 : Int) * 1241611896250354115041 * 2744893156151633954790364552427321524037914694172719958481592512849996885239027321053955 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH1) = N3.frac (234542167667149075400028670755003310210763378097202771712568334829330896569867300437308690578758938123947) (1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 + (234542167667149075400028670755003310210763378097202771712568334829330896569867300437308690578758938123947 : Int) * 1) * (1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 : Int) = (1136265207705683680773960881480150603263225086024275376544390176931051448202788372724845610879500056084136332 : Int) * 1 * 1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH1)) = N3.frac (1136265207705683680773960881480150603263225086024275376544390176931051448202788372724845610879500056084136332) (1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1136265207705683680773960881480150603263225086024275376544390176931051448202788372724845610879500056084136332 : Int) * 1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 = (1136265207705683680773960881480150603263225086024275376544390176931051448202788372724845610879500056084136332 : Int) * 1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P05LogY ^ 2) * q11EdgeEndpointPi082P05LogH1)) = q11EdgeEndpointPi082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P05LogY ^ 2) 0 5 q11EdgeEndpointPi082P05LogH1 q11EdgeEndpointPi082P05LogH0 q11EdgeEndpointPi082P05LogH1_exact hBridge32
theorem q11EdgeEndpointPi082P05LogP0_exact : (q11EdgeEndpointPi082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P05LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P05LogP1_exact : (q11EdgeEndpointPi082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P05LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogP1 = N3.frac (768734945979146721) (1241611896250354115041) := by simp only [q11EdgeEndpointPi082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge10 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (768734945979146721 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 1 * 1241611896250354115041 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05LogP0 * (q11EdgeEndpointPi082P05LogY ^ 2)) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (768734945979146721 : Int) * 1241611896250354115041 = (768734945979146721 : Int) * 1241611896250354115041 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P05LogP0 * (q11EdgeEndpointPi082P05LogY ^ 2)) = q11EdgeEndpointPi082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P05LogY ^ 2) 0 q11EdgeEndpointPi082P05LogP0 q11EdgeEndpointPi082P05LogP1 q11EdgeEndpointPi082P05LogP0_exact hBridge19
theorem q11EdgeEndpointPi082P05LogP2_exact : (q11EdgeEndpointPi082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P05LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogP2 = N3.frac (590953417169561627388458991245051841) (1541600100910400110957593438389962262431681) := by simp only [q11EdgeEndpointPi082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P05LogP1 = N3.frac (768734945979146721) (1241611896250354115041) := by simp only [q11EdgeEndpointPi082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge10 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge9.trans hBridge8
  have hInt11 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1541600100910400110957593438389962262431681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (768734945979146721 : Int) * (768734945979146721 : Int) * (1541600100910400110957593438389962262431681 : Int) = (590953417169561627388458991245051841 : Int) * 1241611896250354115041 * 1241611896250354115041 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05LogP1 * (q11EdgeEndpointPi082P05LogY ^ 2)) = N3.frac (590953417169561627388458991245051841) (1541600100910400110957593438389962262431681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1541600100910400110957593438389962262431681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1541600100910400110957593438389962262431681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (590953417169561627388458991245051841 : Int) * 1541600100910400110957593438389962262431681 = (590953417169561627388458991245051841 : Int) * 1541600100910400110957593438389962262431681 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P05LogP1 * (q11EdgeEndpointPi082P05LogY ^ 2)) = q11EdgeEndpointPi082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P05LogY ^ 2) 1 q11EdgeEndpointPi082P05LogP1 q11EdgeEndpointPi082P05LogP2 q11EdgeEndpointPi082P05LogP1_exact hBridge19
theorem q11EdgeEndpointPi082P05LogP3_exact : (q11EdgeEndpointPi082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P05LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogP3 = N3.frac (454286543224035113989898884734353823033843962590163361) (1914069024551099136895207482848536744373436374945645697477013921) := by simp only [q11EdgeEndpointPi082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P05LogP2 = N3.frac (590953417169561627388458991245051841) (1541600100910400110957593438389962262431681) := by simp only [q11EdgeEndpointPi082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge10 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge9.trans hBridge8
  have hInt11 : (1541600100910400110957593438389962262431681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1914069024551099136895207482848536744373436374945645697477013921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (590953417169561627388458991245051841 : Int) * (768734945979146721 : Int) * (1914069024551099136895207482848536744373436374945645697477013921 : Int) = (454286543224035113989898884734353823033843962590163361 : Int) * 1541600100910400110957593438389962262431681 * 1241611896250354115041 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05LogP2 * (q11EdgeEndpointPi082P05LogY ^ 2)) = N3.frac (454286543224035113989898884734353823033843962590163361) (1914069024551099136895207482848536744373436374945645697477013921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1914069024551099136895207482848536744373436374945645697477013921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1914069024551099136895207482848536744373436374945645697477013921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (454286543224035113989898884734353823033843962590163361 : Int) * 1914069024551099136895207482848536744373436374945645697477013921 = (454286543224035113989898884734353823033843962590163361 : Int) * 1914069024551099136895207482848536744373436374945645697477013921 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P05LogP2 * (q11EdgeEndpointPi082P05LogY ^ 2)) = q11EdgeEndpointPi082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P05LogY ^ 2) 2 q11EdgeEndpointPi082P05LogP2 q11EdgeEndpointPi082P05LogP3 q11EdgeEndpointPi082P05LogP2_exact hBridge19
theorem q11EdgeEndpointPi082P05LogP4_exact : (q11EdgeEndpointPi082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P05LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogP4 = N3.frac (349225941264381935223332399963895545869661273597733876855155266777489281) (2376530871126955805013302642794217769729796272011012951066313863939391242631192485761) := by simp only [q11EdgeEndpointPi082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P05LogP3 = N3.frac (454286543224035113989898884734353823033843962590163361) (1914069024551099136895207482848536744373436374945645697477013921) := by simp only [q11EdgeEndpointPi082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge10 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge9.trans hBridge8
  have hInt11 : (1914069024551099136895207482848536744373436374945645697477013921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2376530871126955805013302642794217769729796272011012951066313863939391242631192485761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (454286543224035113989898884734353823033843962590163361 : Int) * (768734945979146721 : Int) * (2376530871126955805013302642794217769729796272011012951066313863939391242631192485761 : Int) = (349225941264381935223332399963895545869661273597733876855155266777489281 : Int) * 1914069024551099136895207482848536744373436374945645697477013921 * 1241611896250354115041 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05LogP3 * (q11EdgeEndpointPi082P05LogY ^ 2)) = N3.frac (349225941264381935223332399963895545869661273597733876855155266777489281) (2376530871126955805013302642794217769729796272011012951066313863939391242631192485761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2376530871126955805013302642794217769729796272011012951066313863939391242631192485761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2376530871126955805013302642794217769729796272011012951066313863939391242631192485761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (349225941264381935223332399963895545869661273597733876855155266777489281 : Int) * 2376530871126955805013302642794217769729796272011012951066313863939391242631192485761 = (349225941264381935223332399963895545869661273597733876855155266777489281 : Int) * 2376530871126955805013302642794217769729796272011012951066313863939391242631192485761 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P05LogP3 * (q11EdgeEndpointPi082P05LogY ^ 2)) = q11EdgeEndpointPi082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P05LogY ^ 2) 3 q11EdgeEndpointPi082P05LogP3 q11EdgeEndpointPi082P05LogP4 q11EdgeEndpointPi082P05LogP3_exact hBridge19
theorem q11EdgeEndpointPi082P05LogP5_exact : (q11EdgeEndpointPi082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P05LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogP5 = N3.frac (268462185092391312710060161168523566557567878452567833372789555525996621078683411103797601) (2950729001397445536879378838465962597280556682197865386422539243107070434561606507595865719971224148431201) := by simp only [q11EdgeEndpointPi082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P05LogP4 = N3.frac (349225941264381935223332399963895545869661273597733876855155266777489281) (2376530871126955805013302642794217769729796272011012951066313863939391242631192485761) := by simp only [q11EdgeEndpointPi082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge10 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge9.trans hBridge8
  have hInt11 : (2376530871126955805013302642794217769729796272011012951066313863939391242631192485761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2950729001397445536879378838465962597280556682197865386422539243107070434561606507595865719971224148431201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (349225941264381935223332399963895545869661273597733876855155266777489281 : Int) * (768734945979146721 : Int) * (2950729001397445536879378838465962597280556682197865386422539243107070434561606507595865719971224148431201 : Int) = (268462185092391312710060161168523566557567878452567833372789555525996621078683411103797601 : Int) * 2376530871126955805013302642794217769729796272011012951066313863939391242631192485761 * 1241611896250354115041 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05LogP4 * (q11EdgeEndpointPi082P05LogY ^ 2)) = N3.frac (268462185092391312710060161168523566557567878452567833372789555525996621078683411103797601) (2950729001397445536879378838465962597280556682197865386422539243107070434561606507595865719971224148431201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2950729001397445536879378838465962597280556682197865386422539243107070434561606507595865719971224148431201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2950729001397445536879378838465962597280556682197865386422539243107070434561606507595865719971224148431201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (268462185092391312710060161168523566557567878452567833372789555525996621078683411103797601 : Int) * 2950729001397445536879378838465962597280556682197865386422539243107070434561606507595865719971224148431201 = (268462185092391312710060161168523566557567878452567833372789555525996621078683411103797601 : Int) * 2950729001397445536879378838465962597280556682197865386422539243107070434561606507595865719971224148431201 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P05LogP4 * (q11EdgeEndpointPi082P05LogY ^ 2)) = q11EdgeEndpointPi082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P05LogY ^ 2) 4 q11EdgeEndpointPi082P05LogP4 q11EdgeEndpointPi082P05LogP5 q11EdgeEndpointPi082P05LogP4_exact hBridge19
theorem q11EdgeEndpointPi082P05LogP6_exact : (q11EdgeEndpointPi082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P05LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082P05LogP6 = N3.frac (206376263354443123940355934831517130189727160982069264418358891540892722491434554493562583075245356666816321) (3663660230745996150472214612633433569740524982161540730956347274445634962365744762556767536339306287168313040833038154827794241) := by simp only [q11EdgeEndpointPi082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P05LogP5 = N3.frac (268462185092391312710060161168523566557567878452567833372789555525996621078683411103797601) (2950729001397445536879378838465962597280556682197865386422539243107070434561606507595865719971224148431201) := by simp only [q11EdgeEndpointPi082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge10 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge9.trans hBridge8
  have hInt11 : (2950729001397445536879378838465962597280556682197865386422539243107070434561606507595865719971224148431201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3663660230745996150472214612633433569740524982161540730956347274445634962365744762556767536339306287168313040833038154827794241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (268462185092391312710060161168523566557567878452567833372789555525996621078683411103797601 : Int) * (768734945979146721 : Int) * (3663660230745996150472214612633433569740524982161540730956347274445634962365744762556767536339306287168313040833038154827794241 : Int) = (206376263354443123940355934831517130189727160982069264418358891540892722491434554493562583075245356666816321 : Int) * 2950729001397445536879378838465962597280556682197865386422539243107070434561606507595865719971224148431201 * 1241611896250354115041 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05LogP5 * (q11EdgeEndpointPi082P05LogY ^ 2)) = N3.frac (206376263354443123940355934831517130189727160982069264418358891540892722491434554493562583075245356666816321) (3663660230745996150472214612633433569740524982161540730956347274445634962365744762556767536339306287168313040833038154827794241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3663660230745996150472214612633433569740524982161540730956347274445634962365744762556767536339306287168313040833038154827794241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3663660230745996150472214612633433569740524982161540730956347274445634962365744762556767536339306287168313040833038154827794241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (206376263354443123940355934831517130189727160982069264418358891540892722491434554493562583075245356666816321 : Int) * 3663660230745996150472214612633433569740524982161540730956347274445634962365744762556767536339306287168313040833038154827794241 = (206376263354443123940355934831517130189727160982069264418358891540892722491434554493562583075245356666816321 : Int) * 3663660230745996150472214612633433569740524982161540730956347274445634962365744762556767536339306287168313040833038154827794241 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P05LogP5 * (q11EdgeEndpointPi082P05LogY ^ 2)) = q11EdgeEndpointPi082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P05LogY ^ 2) 5 q11EdgeEndpointPi082P05LogP5 q11EdgeEndpointPi082P05LogP6 q11EdgeEndpointPi082P05LogP5_exact hBridge19
def q11EdgeEndpointPi082P05LogPositive : QI := ⟨((54728665179 : Rat) / 1099511627776), ((54728665181 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082P05LogPositive_exact : logPos q11EdgeEndpointPi082P05LogArgument q11EdgeEndpointPi082P05LogK = q11EdgeEndpointPi082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082P05LogArgument q11EdgeEndpointPi082P05LogK q11EdgeEndpointPi082P05LogDown q11EdgeEndpointPi082P05LogUp q11EdgeEndpointPi082P05LogY q11EdgeEndpointPi082P05LogH0 q11EdgeEndpointPi082P05LogP6 q11EdgeEndpointPi082P05LogPositive
    q11EdgeEndpointPi082P05LogDown_exact q11EdgeEndpointPi082P05LogUp_exact q11EdgeEndpointPi082P05LogY_exact q11EdgeEndpointPi082P05LogH0_exact q11EdgeEndpointPi082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P05LogDown = N3.frac (18056644495) (17179869184) := by simp only [q11EdgeEndpointPi082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P05LogUp = N3.frac (1155625247681) (1099511627776) := by simp only [q11EdgeEndpointPi082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P05LogY = N3.frac (876775311) (35236513679) := by simp only [q11EdgeEndpointPi082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P05LogH0 = N3.frac (1136265207705683680773960881480150603263225086024275376544390176931051448202788372724845610879500056084136332) (1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385) := by simp only [q11EdgeEndpointPi082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082P05LogP6 = N3.frac (206376263354443123940355934831517130189727160982069264418358891540892722491434554493562583075245356666816321) (3663660230745996150472214612633433569740524982161540730956347274445634962365744762556767536339306287168313040833038154827794241) := by simp only [q11EdgeEndpointPi082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 17179869184 < (18056644495 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (35236513679 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 35236513679 ≤ (876775311 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpointPi082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (876775311 : Int) * (1136265207705683680773960881480150603263225086024275376544390176931051448202788372724845610879500056084136332 : Int) * (40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415 : Int) = (996249280864630405678214272561593185502951789661935796819349802684067659055000166563010427905858645197686074655699252 : Int) * 35236513679 * 1136030665538016531698560852809395599953014322646178173772677608596222117306218505424408302188921297146012385 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogH0) = N3.frac (996249280864630405678214272561593185502951789661935796819349802684067659055000166563010427905858645197686074655699252) (40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (996249280864630405678214272561593185502951789661935796819349802684067659055000166563010427905858645197686074655699252 : Int) * (40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415 : Int) = (1992498561729260811356428545123186371005903579323871593638699605368135318110000333126020855811717290395372149311398504 : Int) * 1 * 40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogH0)) = N3.frac (1992498561729260811356428545123186371005903579323871593638699605368135318110000333126020855811717290395372149311398504) (40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3663660230745996150472214612633433569740524982161540730956347274445634962365744762556767536339306287168313040833038154827794241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (129094613835889589730595532507481668192899809014576360954058989487877983493241215526854146308243095573176964638667434497718491662393922639 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (876775311 : Int) * (206376263354443123940355934831517130189727160982069264418358891540892722491434554493562583075245356666816321 : Int) * (129094613835889589730595532507481668192899809014576360954058989487877983493241215526854146308243095573176964638667434497718491662393922639 : Int) = (180945612485609773224617120212599164423925520575200844733947851240381485980064226352239781273761583992853803224650831 : Int) * 35236513679 * 3663660230745996150472214612633433569740524982161540730956347274445634962365744762556767536339306287168313040833038154827794241 := by decide +kernel
  have hBridge31 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogP6) = N3.frac (180945612485609773224617120212599164423925520575200844733947851240381485980064226352239781273761583992853803224650831) (129094613835889589730595532507481668192899809014576360954058989487877983493241215526854146308243095573176964638667434497718491662393922639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (35236513679 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (876775311 : Int) * (876775311 : Int) * (1241611896250354115041 : Int) = (768734945979146721 : Int) * 35236513679 * 35236513679 := by decide +kernel
  have hBridge36 : (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) = N3.frac (768734945979146721) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpointPi082P05LogY ^ 2) = (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogY) := pow_two q11EdgeEndpointPi082P05LogY
  have hBridge38 : (q11EdgeEndpointPi082P05LogY ^ 2) = N3.frac (768734945979146721) (1241611896250354115041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1241611896250354115041 - (768734945979146721 : Int) * 1) * (1241611896250354115041 : Int) = (1240843161304374968320 : Int) * 1 * 1241611896250354115041 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpointPi082P05LogY ^ 2)) = N3.frac (1240843161304374968320) (1241611896250354115041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (129094613835889589730595532507481668192899809014576360954058989487877983493241215526854146308243095573176964638667434497718491662393922639 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1241611896250354115041 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (129014685847688902347788108225384192689129669195937357117437998118703838024960904547338087581120974013826020104899528235235614821481185280 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1240843161304374968320 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (180945612485609773224617120212599164423925520575200844733947851240381485980064226352239781273761583992853803224650831 : Int) * 1241611896250354115041 * (129014685847688902347788108225384192689129669195937357117437998118703838024960904547338087581120974013826020104899528235235614821481185280 : Int) = (180945612485609773224617120212599164423925520575200844733947851240381485980064226352239781273761583992853803224650831 : Int) * 129094613835889589730595532507481668192899809014576360954058989487877983493241215526854146308243095573176964638667434497718491662393922639 * (1240843161304374968320 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P05LogY ^ 2))) = N3.frac (180945612485609773224617120212599164423925520575200844733947851240381485980064226352239781273761583992853803224650831) (129014685847688902347788108225384192689129669195937357117437998118703838024960904547338087581120974013826020104899528235235614821481185280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (129014685847688902347788108225384192689129669195937357117437998118703838024960904547338087581120974013826020104899528235235614821481185280 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (64507342923844451173894054112692096344564834597968678558718999059351919012480452273669043790560487006913010052449764117617807410740592640 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (180945612485609773224617120212599164423925520575200844733947851240381485980064226352239781273761583992853803224650831 : Int) * (64507342923844451173894054112692096344564834597968678558718999059351919012480452273669043790560487006913010052449764117617807410740592640 : Int) = (180945612485609773224617120212599164423925520575200844733947851240381485980064226352239781273761583992853803224650831 : Int) * 1 * 129014685847688902347788108225384192689129669195937357117437998118703838024960904547338087581120974013826020104899528235235614821481185280 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P05LogY ^ 2)))) = N3.frac (180945612485609773224617120212599164423925520575200844733947851240381485980064226352239781273761583992853803224650831) (64507342923844451173894054112692096344564834597968678558718999059351919012480452273669043790560487006913010052449764117617807410740592640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeEndpointPi082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeEndpointPi082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeEndpointPi082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1155625247681 : Int) * 17179869184 - (18056644495 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge70 : (q11EdgeEndpointPi082P05LogUp - q11EdgeEndpointPi082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1155625247680 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (18056644495 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 17179869184 * (1155625247680 : Int) = (1 : Int) * 1099511627776 * (18056644495 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpointPi082P05LogUp - q11EdgeEndpointPi082P05LogDown) / q11EdgeEndpointPi082P05LogDown) = N3.frac (1) (1155625247680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (64507342923844451173894054112692096344564834597968678558718999059351919012480452273669043790560487006913010052449764117617807410740592640 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1992498561729260811356428545123186371005903579323871593638699605368135318110000333126020855811717290395372149311398504 : Int) * 64507342923844451173894054112692096344564834597968678558718999059351919012480452273669043790560487006913010052449764117617807410740592640 - (180945612485609773224617120212599164423925520575200844733947851240381485980064226352239781273761583992853803224650831 : Int) * 40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415) * (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 : Int) = (247237821423055629782159669586099662025834250663812338289200688274507205226413620299925545954310909371667462409101091158080094498691425341 : Int) * 40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415 * 64507342923844451173894054112692096344564834597968678558718999059351919012480452273669043790560487006913010052449764117617807410740592640 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P05LogY ^ 2))))) = N3.frac (247237821423055629782159669586099662025834250663812338289200688274507205226413620299925545954310909371667462409101091158080094498691425341) (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpointPi082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((247237821423055629782159669586099662025834250663812338289200688274507205226413620299925545954310909371667462409101091158080094498691425341 : Int) * 1 + (0 : Int) * 4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280) * (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 : Int) = (247237821423055629782159669586099662025834250663812338289200688274507205226413620299925545954310909371667462409101091158080094498691425341 : Int) * 4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P05LogY ^ 2))))) + ((q11EdgeEndpointPi082P05LogK : Rat) * L2.lo)) = N3.frac (247237821423055629782159669586099662025834250663812338289200688274507205226413620299925545954310909371667462409101091158080094498691425341) (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (64507342923844451173894054112692096344564834597968678558718999059351919012480452273669043790560487006913010052449764117617807410740592640 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (993413081027204548077968433335458283706298452808717649804272585514019552792198965014503274374631499906460354807726367411314234125405126656 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1992498561729260811356428545123186371005903579323871593638699605368135318110000333126020855811717290395372149311398504 : Int) * 64507342923844451173894054112692096344564834597968678558718999059351919012480452273669043790560487006913010052449764117617807410740592640 + (180945612485609773224617120212599164423925520575200844733947851240381485980064226352239781273761583992853803224650831 : Int) * 40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415) * (993413081027204548077968433335458283706298452808717649804272585514019552792198965014503274374631499906460354807726367411314234125405126656 : Int) = (49447564284611125962005058781776713420485057435310521922097043688617627063088317878188858959048160045982477745052075018595916039057530663 : Int) * 40029760085993793413724476594632173637466800937204976697212193591757788624182910998150098840561090929139889064355914415 * 64507342923844451173894054112692096344564834597968678558718999059351919012480452273669043790560487006913010052449764117617807410740592640 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P05LogY ^ 2))))) = N3.frac (49447564284611125962005058781776713420485057435310521922097043688617627063088317878188858959048160045982477745052075018595916039057530663) (993413081027204548077968433335458283706298452808717649804272585514019552792198965014503274374631499906460354807726367411314234125405126656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (993413081027204548077968433335458283706298452808717649804272585514019552792198965014503274374631499906460354807726367411314234125405126656 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1155625247680 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((49447564284611125962005058781776713420485057435310521922097043688617627063088317878188858959048160045982477745052075018595916039057530663 : Int) * 1155625247680 + (1 : Int) * 993413081027204548077968433335458283706298452808717649804272585514019552792198965014503274374631499906460354807726367411314234125405126656) * (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 : Int) = (247237821427353792570927031168156737715641853049610441368261156557162346961667101323297955731719135005396823821028827016491497488202652611 : Int) * 993413081027204548077968433335458283706298452808717649804272585514019552792198965014503274374631499906460354807726367411314234125405126656 * 1155625247680 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P05LogY ^ 2))))) + ((q11EdgeEndpointPi082P05LogUp - q11EdgeEndpointPi082P05LogDown) / q11EdgeEndpointPi082P05LogDown)) = N3.frac (247237821427353792570927031168156737715641853049610441368261156557162346961667101323297955731719135005396823821028827016491497488202652611) (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpointPi082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((247237821427353792570927031168156737715641853049610441368261156557162346961667101323297955731719135005396823821028827016491497488202652611 : Int) * 1 + (0 : Int) * 4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280) * (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 : Int) = (247237821427353792570927031168156737715641853049610441368261156557162346961667101323297955731719135005396823821028827016491497488202652611 : Int) * 4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P05LogY ^ 2))))) + ((q11EdgeEndpointPi082P05LogUp - q11EdgeEndpointPi082P05LogDown) / q11EdgeEndpointPi082P05LogDown)) + ((q11EdgeEndpointPi082P05LogK : Rat) * L2.hi)) = N3.frac (247237821427353792570927031168156737715641853049610441368261156557162346961667101323297955731719135005396823821028827016491497488202652611) (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 : Nat) := by decide +kernel
  have hInt113 : (54728665179 : Int) * 4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 ≤ (247237821423055629782159669586099662025834250663812338289200688274507205226413620299925545954310909371667462409101091158080094498691425341 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (247237821423055629782159669586099662025834250663812338289200688274507205226413620299925545954310909371667462409101091158080094498691425341 : Int) * 1099511627776 < ((54728665179 : Int)+1) * 4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P05LogY ^ 2))))) + ((q11EdgeEndpointPi082P05LogK : Rat) * L2.lo))) = N3.frac (54728665179) 1099511627776 := root129_rdn_cert (54728665179 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 : Nat) := by decide +kernel
  have hInt117 : ((54728665181 : Int)-1) * 4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 < (247237821427353792570927031168156737715641853049610441368261156557162346961667101323297955731719135005396823821028827016491497488202652611 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (247237821427353792570927031168156737715641853049610441368261156557162346961667101323297955731719135005396823821028827016491497488202652611 : Int) * 1099511627776 ≤ (54728665181 : Int) * 4967065405136022740389842166677291418531492264043588249021362927570097763960994825072516371873157499532301774038631837056571170627025633280 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P05LogY ^ 2))))) + ((q11EdgeEndpointPi082P05LogUp - q11EdgeEndpointPi082P05LogDown) / q11EdgeEndpointPi082P05LogDown)) + ((q11EdgeEndpointPi082P05LogK : Rat) * L2.hi))) = N3.frac (54728665181) 1099511627776 := root129_rup_cert (54728665181 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpointPi082P05LogPositive.lo = N3.frac (54728665179) (1099511627776) := by simp only [q11EdgeEndpointPi082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpointPi082P05LogPositive.hi = N3.frac (54728665181) (1099511627776) := by simp only [q11EdgeEndpointPi082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (54728665179 : Int) * 1099511627776 = (54728665179 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P05LogY ^ 2))))) + ((q11EdgeEndpointPi082P05LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (54728665181 : Int) * 1099511627776 = (54728665181 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P05LogY * q11EdgeEndpointPi082P05LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P05LogY ^ 2))))) + ((q11EdgeEndpointPi082P05LogUp - q11EdgeEndpointPi082P05LogDown) / q11EdgeEndpointPi082P05LogDown)) + ((q11EdgeEndpointPi082P05LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpointPi082P05LogValue : QI := ⟨((54728665179 : Rat) / 1099511627776), ((54728665181 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082P05LogValue_exact : logI q11EdgeEndpointPi082P05LogArgument = q11EdgeEndpointPi082P05LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082P05LogArgument q11EdgeEndpointPi082P05LogK q11EdgeEndpointPi082P05LogPositive q11EdgeEndpointPi082P05LogValue q11EdgeEndpointPi082P05LogK_exact q11EdgeEndpointPi082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P05LogArgument = N3.frac (6568969) (6250000) := by simp only [q11EdgeEndpointPi082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6250000 < (6568969 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P05LogPositive.lo = N3.frac (54728665179) (1099511627776) := by simp only [q11EdgeEndpointPi082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P05LogPositive.hi = N3.frac (54728665181) (1099511627776) := by simp only [q11EdgeEndpointPi082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P05LogValue.lo = N3.frac (54728665179) (1099511627776) := by simp only [q11EdgeEndpointPi082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P05LogValue.hi = N3.frac (54728665181) (1099511627776) := by simp only [q11EdgeEndpointPi082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (54728665179 : Int) * 1099511627776 = (54728665179 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P05LogPositive.lo = q11EdgeEndpointPi082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (54728665181 : Int) * 1099511627776 = (54728665181 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P05LogPositive.hi = q11EdgeEndpointPi082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082P05AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082P05AtanArgument = q11EdgeEndpointPi082P05AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P05AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P05AtanArgument = q11EdgeEndpointPi082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P05AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082P05AtanMagnitude = q11EdgeEndpointPi082P05AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P05AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P05AtanMagnitude = q11EdgeEndpointPi082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P05AtanIndex_exact : atIdx q11EdgeEndpointPi082P05AtanReduced = q11EdgeEndpointPi082P05AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082P05AtanIndex]
theorem q11EdgeEndpointPi082P05AtanRatio_exact : (q11EdgeEndpointPi082P05AtanReduced - (q11EdgeEndpointPi082P05AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082P05AtanReduced * ((q11EdgeEndpointPi082P05AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082P05AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P05AtanReduced - ((q11EdgeEndpointPi082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P05AtanReduced * ((q11EdgeEndpointPi082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082P05AtanReduced * ((q11EdgeEndpointPi082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P05AtanReduced - ((q11EdgeEndpointPi082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P05AtanReduced * ((q11EdgeEndpointPi082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082P05AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P05AtanReduced - ((q11EdgeEndpointPi082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P05AtanReduced * ((q11EdgeEndpointPi082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082P05AtanDown_exact : rdn q11EdgeEndpointPi082P05AtanRatio = q11EdgeEndpointPi082P05AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082P05AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082P05AtanRatio) = q11EdgeEndpointPi082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082P05AtanUp_exact : rup q11EdgeEndpointPi082P05AtanRatio = q11EdgeEndpointPi082P05AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082P05AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P05AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082P05AtanRatio) = q11EdgeEndpointPi082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082P05AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082P05AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082P05AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082P05AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P05AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P05AtanH6_exact : hsum (-q11EdgeEndpointPi082P05AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082P05AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082P05AtanH5_exact : hsum (-q11EdgeEndpointPi082P05AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082P05AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH6)) = q11EdgeEndpointPi082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P05AtanDown ^ 2) 5 0 q11EdgeEndpointPi082P05AtanH6 q11EdgeEndpointPi082P05AtanH5 q11EdgeEndpointPi082P05AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082P05AtanH4_exact : hsum (-q11EdgeEndpointPi082P05AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082P05AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P05AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH5)) = q11EdgeEndpointPi082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P05AtanDown ^ 2) 4 1 q11EdgeEndpointPi082P05AtanH5 q11EdgeEndpointPi082P05AtanH4 q11EdgeEndpointPi082P05AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082P05AtanH3_exact : hsum (-q11EdgeEndpointPi082P05AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082P05AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P05AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P05AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH4)) = q11EdgeEndpointPi082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P05AtanDown ^ 2) 3 2 q11EdgeEndpointPi082P05AtanH4 q11EdgeEndpointPi082P05AtanH3 q11EdgeEndpointPi082P05AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082P05AtanH2_exact : hsum (-q11EdgeEndpointPi082P05AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082P05AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P05AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P05AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH3)) = q11EdgeEndpointPi082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P05AtanDown ^ 2) 2 3 q11EdgeEndpointPi082P05AtanH3 q11EdgeEndpointPi082P05AtanH2 q11EdgeEndpointPi082P05AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082P05AtanH1_exact : hsum (-q11EdgeEndpointPi082P05AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082P05AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P05AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P05AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH2)) = q11EdgeEndpointPi082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P05AtanDown ^ 2) 1 4 q11EdgeEndpointPi082P05AtanH2 q11EdgeEndpointPi082P05AtanH1 q11EdgeEndpointPi082P05AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082P05AtanH0_exact : hsum (-q11EdgeEndpointPi082P05AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082P05AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P05AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P05AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P05AtanDown ^ 2)) * q11EdgeEndpointPi082P05AtanH1)) = q11EdgeEndpointPi082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P05AtanDown ^ 2) 0 5 q11EdgeEndpointPi082P05AtanH1 q11EdgeEndpointPi082P05AtanH0 q11EdgeEndpointPi082P05AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082P05AtanP0_exact : (q11EdgeEndpointPi082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P05AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P05AtanP1_exact : (q11EdgeEndpointPi082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P05AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05AtanP0 * (q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P05AtanP0 * (q11EdgeEndpointPi082P05AtanDown ^ 2)) = q11EdgeEndpointPi082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P05AtanDown ^ 2) 0 q11EdgeEndpointPi082P05AtanP0 q11EdgeEndpointPi082P05AtanP1 q11EdgeEndpointPi082P05AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082P05AtanP2_exact : (q11EdgeEndpointPi082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P05AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P05AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05AtanP1 * (q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P05AtanP1 * (q11EdgeEndpointPi082P05AtanDown ^ 2)) = q11EdgeEndpointPi082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P05AtanDown ^ 2) 1 q11EdgeEndpointPi082P05AtanP1 q11EdgeEndpointPi082P05AtanP2 q11EdgeEndpointPi082P05AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082P05AtanP3_exact : (q11EdgeEndpointPi082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P05AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P05AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05AtanP2 * (q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P05AtanP2 * (q11EdgeEndpointPi082P05AtanDown ^ 2)) = q11EdgeEndpointPi082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P05AtanDown ^ 2) 2 q11EdgeEndpointPi082P05AtanP2 q11EdgeEndpointPi082P05AtanP3 q11EdgeEndpointPi082P05AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082P05AtanP4_exact : (q11EdgeEndpointPi082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P05AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P05AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05AtanP3 * (q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P05AtanP3 * (q11EdgeEndpointPi082P05AtanDown ^ 2)) = q11EdgeEndpointPi082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P05AtanDown ^ 2) 3 q11EdgeEndpointPi082P05AtanP3 q11EdgeEndpointPi082P05AtanP4 q11EdgeEndpointPi082P05AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082P05AtanP5_exact : (q11EdgeEndpointPi082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P05AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P05AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05AtanP4 * (q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P05AtanP4 * (q11EdgeEndpointPi082P05AtanDown ^ 2)) = q11EdgeEndpointPi082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P05AtanDown ^ 2) 4 q11EdgeEndpointPi082P05AtanP4 q11EdgeEndpointPi082P05AtanP5 q11EdgeEndpointPi082P05AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082P05AtanP6_exact : (q11EdgeEndpointPi082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P05AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082P05AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P05AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanDown) := pow_two q11EdgeEndpointPi082P05AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P05AtanP5 * (q11EdgeEndpointPi082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P05AtanP5 * (q11EdgeEndpointPi082P05AtanDown ^ 2)) = q11EdgeEndpointPi082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P05AtanDown ^ 2) 5 q11EdgeEndpointPi082P05AtanP5 q11EdgeEndpointPi082P05AtanP6 q11EdgeEndpointPi082P05AtanP5_exact hBridge19
def q11EdgeEndpointPi082P05AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P05AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P05AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P05AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082P05AtanSeries_exact : atser q11EdgeEndpointPi082P05AtanRatio = q11EdgeEndpointPi082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082P05AtanRatio q11EdgeEndpointPi082P05AtanDown q11EdgeEndpointPi082P05AtanUp q11EdgeEndpointPi082P05AtanH0 q11EdgeEndpointPi082P05AtanP6 q11EdgeEndpointPi082P05AtanSeries
    q11EdgeEndpointPi082P05AtanDown_exact q11EdgeEndpointPi082P05AtanUp_exact q11EdgeEndpointPi082P05AtanH0_exact q11EdgeEndpointPi082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P05AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P05AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P05AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanH0) - ((q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanH0) + ((q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P05AtanUp - q11EdgeEndpointPi082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanH0) + ((q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P05AtanUp - q11EdgeEndpointPi082P05AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082P05AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082P05AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanH0) - ((q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanH0) + ((q11EdgeEndpointPi082P05AtanDown * q11EdgeEndpointPi082P05AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P05AtanUp - q11EdgeEndpointPi082P05AtanDown)) = q11EdgeEndpointPi082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082P05AtanShifted_exact : atanS q11EdgeEndpointPi082P05AtanReduced = q11EdgeEndpointPi082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082P05AtanReduced q11EdgeEndpointPi082P05AtanRatio q11EdgeEndpointPi082P05AtanIndex q11EdgeEndpointPi082P05AtanSeries q11EdgeEndpointPi082P05AtanShifted
    q11EdgeEndpointPi082P05AtanIndex_exact q11EdgeEndpointPi082P05AtanRatio_exact q11EdgeEndpointPi082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P05AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P05AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082P05AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082P05AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082P05AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082P05AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082P05AtanSeries.lo) = q11EdgeEndpointPi082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082P05AtanSeries.hi) = q11EdgeEndpointPi082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082P05AtanPositive_exact : atanP q11EdgeEndpointPi082P05AtanMagnitude = q11EdgeEndpointPi082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082P05AtanMagnitude q11EdgeEndpointPi082P05AtanReduced q11EdgeEndpointPi082P05AtanShifted q11EdgeEndpointPi082P05AtanPositive
    q11EdgeEndpointPi082P05AtanReduced_exact q11EdgeEndpointPi082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P05AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P05AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P05AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P05AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P05AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P05AtanShifted.lo = q11EdgeEndpointPi082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P05AtanShifted.hi = q11EdgeEndpointPi082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082P05AtanValue_exact : atanI q11EdgeEndpointPi082P05AtanArgument = q11EdgeEndpointPi082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082P05AtanArgument q11EdgeEndpointPi082P05AtanMagnitude q11EdgeEndpointPi082P05AtanPositive q11EdgeEndpointPi082P05AtanValue
    q11EdgeEndpointPi082P05AtanMagnitude_exact q11EdgeEndpointPi082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P05AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P05AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P05AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082P05AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082P05AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082P05AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082P05AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082P05AtanPositive.lo) = q11EdgeEndpointPi082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082P05AtanPositive.hi) = q11EdgeEndpointPi082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082P05 : EV := ⟨⟨((68697837939 : Rat) / 68719476736), ((549582703513 : Rat) / 549755813888)⟩, ⟨((54728665179 : Rat) / 2199023255552), ((54728665181 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082P05AtU_exact : edge q11EdgeEndpointPi082P05U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P05 := by
  refine q11Edge082_exact q11EdgeEndpointPi082P05U q11EdgeEndpointPi082Y q11EdgeEndpointPi082P05LogArgument q11EdgeEndpointPi082P05AtanArgument q11EdgeEndpointPi082P05LogValue q11EdgeEndpointPi082P05AtanValue q11EdgeEndpointPi082P05
    q11EdgeEndpointPi082P05LogArgument_exact q11EdgeEndpointPi082P05AtanArgument_exact q11EdgeEndpointPi082P05LogValue_exact q11EdgeEndpointPi082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P05U = N3.frac (-2563) (2500) := by simp only [q11EdgeEndpointPi082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (2500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-2563 : Int) * 1 < (0 : Int) * 2500 := by decide +kernel
  have hBridge19 : q11EdgeEndpointPi082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082P05LogValue.lo = N3.frac (54728665179) (1099511627776) := by simp only [q11EdgeEndpointPi082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082P05LogValue.hi = N3.frac (54728665181) (1099511627776) := by simp only [q11EdgeEndpointPi082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (54728665179 : Int) * (2199023255552 : Int) = (54728665179 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.lo) = N3.frac (54728665179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (54728665181 : Int) * (2199023255552 : Int) = (54728665181 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.hi) = N3.frac (54728665181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082P05AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082P05AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((54728665181 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2144294590371 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2144294590371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2563 : Int) * (-2144294590371 : Int) * (5497558138880000 : Int) = (5495827035120873 : Int) * 2500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.hi) - (1 : Rat))) = N3.frac (5495827035120873) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P05AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5495827035120873 : Int) * 1 + (0 : Int) * 5497558138880000) * (5497558138880000 : Int) = (5495827035120873 : Int) * 5497558138880000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P05AtanValue.lo)) = N3.frac (5495827035120873) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((54728665179 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2144294590373 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2144294590373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2563 : Int) * (-2144294590373 : Int) * (5497558138880000 : Int) = (5495827035125999 : Int) * 2500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.lo) - (1 : Rat))) = N3.frac (5495827035125999) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P05AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((5495827035125999 : Int) * 1 + (0 : Int) * 5497558138880000) * (5497558138880000 : Int) = (5495827035125999 : Int) * 5497558138880000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P05AtanValue.hi)) = N3.frac (5495827035125999) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497558138880000 : Nat) := by decide +kernel
  have hInt79 : (1099165407024 : Int) * 5497558138880000 ≤ (5495827035120873 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5495827035120873 : Int) * 1099511627776 < ((1099165407024 : Int)+1) * 5497558138880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P05AtanValue.lo))) = N3.frac (1099165407024) 1099511627776 := root129_rdn_cert (1099165407024 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497558138880000 : Nat) := by decide +kernel
  have hInt83 : ((1099165407026 : Int)-1) * 5497558138880000 < (5495827035125999 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5495827035125999 : Int) * 1099511627776 ≤ (1099165407026 : Int) * 5497558138880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P05AtanValue.hi))) = N3.frac (1099165407026) 1099511627776 := root129_rup_cert (1099165407026 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082P05.g.lo = N3.frac (68697837939) (68719476736) := by simp only [q11EdgeEndpointPi082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1099165407024 : Int) * 68719476736 = (68697837939 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P05AtanValue.lo))) = q11EdgeEndpointPi082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082P05.g.hi = N3.frac (549582703513) (549755813888) := by simp only [q11EdgeEndpointPi082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1099165407026 : Int) * 549755813888 = (549582703513 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P05AtanValue.hi))) = q11EdgeEndpointPi082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082P05.l.lo = N3.frac (54728665179) (2199023255552) := by simp only [q11EdgeEndpointPi082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (54728665179 : Int) * 2199023255552 = (54728665179 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.lo) = q11EdgeEndpointPi082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082P05.l.hi = N3.frac (54728665181) (2199023255552) := by simp only [q11EdgeEndpointPi082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (54728665181 : Int) * 2199023255552 = (54728665181 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P05LogValue.hi) = q11EdgeEndpointPi082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082P05.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082P05AtanValue.lo = q11EdgeEndpointPi082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082P05.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082P05AtanValue.hi = q11EdgeEndpointPi082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082P05_exact : edge (q11EdgeEndpointPi082X - pinnedEdge 5) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P05 := by
  rw [q11EdgeEndpointPi082P05U_exact]
  exact q11EdgeEndpointPi082P05AtU_exact

end Li2Lean.P0.Q11Data
end
