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

def q11EdgeEndpoint0082P00U : Rat := ((5391 : Rat) / 2500)
def q11EdgeEndpoint0082P00LogArgument : Rat := ((29062881 : Rat) / 6250000)
def q11EdgeEndpoint0082P00AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P00U_exact : q11EdgeEndpoint0082X - pinnedEdge 0 = q11EdgeEndpoint0082P00U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 32 - (8 : Int) * 625) * (2500 : Int) = (5391 : Int) * 625 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X - pinnedEdge 0) = N3.frac (5391) (2500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082P00U = N3.frac (5391) (2500) := by simp only [q11EdgeEndpoint0082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5391 : Int) * 2500 = (5391 : Int) * 2500 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X - pinnedEdge 0) = q11EdgeEndpoint0082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082P00LogArgument_exact : q11EdgeEndpoint0082P00U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082P00LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082P00U = N3.frac (5391) (2500) := by simp only [q11EdgeEndpoint0082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5391 : Int) * (5391 : Int) * (6250000 : Int) = (29062881 : Int) * 2500 * 2500 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00U * q11EdgeEndpoint0082P00U) = N3.frac (29062881) (6250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00U ^ 2) = (q11EdgeEndpoint0082P00U * q11EdgeEndpoint0082P00U) := pow_two q11EdgeEndpoint0082P00U
  have hBridge8 : (q11EdgeEndpoint0082P00U ^ 2) = N3.frac (29062881) (6250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpoint0082Y ^ 2) = (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) := pow_two q11EdgeEndpoint0082Y
  have hBridge16 : (q11EdgeEndpoint0082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((29062881 : Int) * 1 + (0 : Int) * 6250000) * (6250000 : Int) = (29062881 : Int) * 6250000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082P00U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (29062881) (6250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082P00LogArgument = N3.frac (29062881) (6250000) := by simp only [q11EdgeEndpoint0082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29062881 : Int) * 6250000 = (29062881 : Int) * 6250000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082P00U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082P00AtanArgument_exact : q11EdgeEndpoint0082P00U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P00AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082P00U = N3.frac (5391) (2500) := by simp only [q11EdgeEndpoint0082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082P00U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082P00U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082P00AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082P00U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082P00AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082P00LogK : Int := 2
def q11EdgeEndpoint0082P00LogDown : Rat := ((639099511923 : Rat) / 549755813888)
def q11EdgeEndpoint0082P00LogUp : Rat := ((1278199023847 : Rat) / 1099511627776)
def q11EdgeEndpoint0082P00LogY : Rat := ((89343698035 : Rat) / 1188855325811)
theorem q11EdgeEndpoint0082P00LogK_exact : logRed q11EdgeEndpoint0082P00LogArgument = q11EdgeEndpoint0082P00LogK := by
  have hBridge1 : q11EdgeEndpoint0082P00LogArgument = N3.frac (29062881) (6250000) := by simp only [q11EdgeEndpoint0082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2269521 : Int) * 29062881 + (-10553411 : Int) * 6250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082P00LogArgument.num = (29062881 : Int) ∧ q11EdgeEndpoint0082P00LogArgument.den = (6250000 : Nat) := N3.canonical hInt2 (2269521) (-10553411) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 24 ≤ 29062881 := by decide +kernel
  have hInt6 : (29062881 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 29062881 = 24 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 22 ≤ 6250000 := by decide +kernel
  have hInt9 : (6250000 : Nat) < 2 ^ (22 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 6250000 = 22 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29062881 : Int) * 1 * (25000000 : Int) = (29062881 : Int) * 6250000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P00LogArgument / pow2z (2 : Int)) = N3.frac (29062881) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (29062881 : Int) * 3 ≤ (4 : Int) * 25000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (25000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 25000000 ≤ (29062881 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (24 : Int) - 22 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 29062881 : Int) - (Nat.log2 6250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082P00LogDown_exact : rdn (q11EdgeEndpoint0082P00LogArgument / pow2z q11EdgeEndpoint0082P00LogK) = q11EdgeEndpoint0082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeEndpoint0082P00LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P00LogArgument = N3.frac (29062881) (6250000) := by simp only [q11EdgeEndpoint0082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29062881 : Int) * 1 * (25000000 : Int) = (29062881 : Int) * 6250000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00LogArgument / pow2z q11EdgeEndpoint0082P00LogK) = N3.frac (29062881) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000000 : Nat) := by decide +kernel
  have hInt17 : (1278199023846 : Int) * 25000000 ≤ (29062881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (29062881 : Int) * 1099511627776 < ((1278199023846 : Int)+1) * 25000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082P00LogArgument / pow2z q11EdgeEndpoint0082P00LogK)) = N3.frac (1278199023846) 1099511627776 := root129_rdn_cert (1278199023846 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P00LogDown = N3.frac (639099511923) (549755813888) := by simp only [q11EdgeEndpoint0082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1278199023846 : Int) * 549755813888 = (639099511923 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082P00LogArgument / pow2z q11EdgeEndpoint0082P00LogK)) = q11EdgeEndpoint0082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P00LogUp_exact : rup (q11EdgeEndpoint0082P00LogArgument / pow2z q11EdgeEndpoint0082P00LogK) = q11EdgeEndpoint0082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeEndpoint0082P00LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P00LogArgument = N3.frac (29062881) (6250000) := by simp only [q11EdgeEndpoint0082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29062881 : Int) * 1 * (25000000 : Int) = (29062881 : Int) * 6250000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00LogArgument / pow2z q11EdgeEndpoint0082P00LogK) = N3.frac (29062881) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000000 : Nat) := by decide +kernel
  have hInt17 : ((1278199023847 : Int)-1) * 25000000 < (29062881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (29062881 : Int) * 1099511627776 ≤ (1278199023847 : Int) * 25000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082P00LogArgument / pow2z q11EdgeEndpoint0082P00LogK)) = N3.frac (1278199023847) 1099511627776 := root129_rup_cert (1278199023847 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P00LogUp = N3.frac (1278199023847) (1099511627776) := by simp only [q11EdgeEndpoint0082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1278199023847 : Int) * 1099511627776 = (1278199023847 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082P00LogArgument / pow2z q11EdgeEndpoint0082P00LogK)) = q11EdgeEndpoint0082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P00LogY_exact : logCoordinate q11EdgeEndpoint0082P00LogDown = q11EdgeEndpoint0082P00LogY := by
  have hBridge1 : q11EdgeEndpoint0082P00LogDown = N3.frac (639099511923) (549755813888) := by simp only [q11EdgeEndpoint0082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((639099511923 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (89343698035 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082P00LogDown - (1 : Rat)) = N3.frac (89343698035) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((639099511923 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188855325811 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082P00LogDown + (1 : Rat)) = N3.frac (1188855325811) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (89343698035 : Int) * 549755813888 * (1188855325811 : Int) = (89343698035 : Int) * 549755813888 * (1188855325811 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082P00LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P00LogDown + (1 : Rat))) = N3.frac (89343698035) (1188855325811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082P00LogDown = ((q11EdgeEndpoint0082P00LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082P00LogDown = N3.frac (89343698035) (1188855325811) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (89343698035 : Int) * 1188855325811 = (89343698035 : Int) * 1188855325811 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082P00LogDown = q11EdgeEndpoint0082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082P00LogH0 : Rat := ((3916001992395811919942278256497472769430241998019727471299123889139877187197747013384151201724316918755778213411400958309468 : Rat) / 3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493)
def q11EdgeEndpoint0082P00LogH1 : Rat := ((924951900534836690857019943943344614453231958692124950365429957594080059934228448781716414306485671 : Rat) / 2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733)
def q11EdgeEndpoint0082P00LogH2 : Rat := ((1964551527605071188716333131722567930954815847745574080831369285306414462048 : Rat) / 9783117844848467641955202247267699308450734699739123213020230265938231940865)
def q11EdgeEndpoint0082P00LogH3 : Rat := ((198638543581581670931752819038209336639546016612959 : Rat) / 1384360711086528719123678741891143613290846729191813)
def q11EdgeEndpoint0082P00LogH4 : Rat := ((15618987510208091956635956 : Rat) / 139924321585208717317964379)
def q11EdgeEndpoint0082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P00LogP1 : Rat := ((7982296378569262861225 : Rat) / 1413376985709178962807721)
def q11EdgeEndpoint0082P00LogP2 : Rat := ((63717055475319968634896528491270073608500625 : Rat) / 1997634503732364674060142484691404925383617213841)
def q11EdgeEndpoint0082P00LogP3 : Rat := ((508608421173743407334120861498117368375688063484827676269700765625 : Rat) / 2823410633433901195369466738028196048614930649275360234637873092622866361)
def q11EdgeEndpoint0082P00LogP4 : Rat := ((4059863158445002394145026633453664214590526805485185535989241419961622298864260625390625 : Rat) / 3990543610502050892898137464842618311373667150653011679359756060803839129164053300605131521973281)
def q11EdgeEndpoint0082P00LogP5 : Rat := ((32407030987142312040743542087623690539917839066794502717655466176094455356772856043247831844160225070791015625 : Rat) / 5640142499552412606055750068889804716748080924445808997657929001089236699241132268812664458738396590982354049374102502601)
def q11EdgeEndpoint0082P00LogP6 : Rat := ((258682526088847961156920833171504581169020902938308253257034906815493870179415405914987123699587518131624235649517377978711181640625 : Rat) / 7971647604987623186543395750720320498358838324329080318102591675487170891384205136509584948557348828096939827720750970123636795575678927665382321)
theorem q11EdgeEndpoint0082P00LogH6_exact : hsum (q11EdgeEndpoint0082P00LogY ^ 2) 6 0 = q11EdgeEndpoint0082P00LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge8 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082P00LogH5_exact : hsum (q11EdgeEndpoint0082P00LogY ^ 2) 5 1 = q11EdgeEndpoint0082P00LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge8 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7982296378569262861225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1413376985709178962807721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH6)) = q11EdgeEndpoint0082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P00LogY ^ 2) 5 0 q11EdgeEndpoint0082P00LogH6 q11EdgeEndpoint0082P00LogH5 q11EdgeEndpoint0082P00LogH6_exact hBridge32
theorem q11EdgeEndpoint0082P00LogH4_exact : hsum (q11EdgeEndpoint0082P00LogY ^ 2) 4 2 = q11EdgeEndpoint0082P00LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge8 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P00LogH4 = N3.frac (15618987510208091956635956) (139924321585208717317964379) := by simp only [q11EdgeEndpoint0082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15547146842800968590884931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7982296378569262861225 : Int) * (1 : Int) * (15547146842800968590884931 : Int) = (7982296378569262861225 : Int) * 1413376985709178962807721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH5) = N3.frac (7982296378569262861225) (15547146842800968590884931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15547146842800968590884931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (139924321585208717317964379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15547146842800968590884931 + (7982296378569262861225 : Int) * 9) * (139924321585208717317964379 : Int) = (15618987510208091956635956 : Int) * 9 * 15547146842800968590884931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH5)) = N3.frac (15618987510208091956635956) (139924321585208717317964379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139924321585208717317964379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (139924321585208717317964379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15618987510208091956635956 : Int) * 139924321585208717317964379 = (15618987510208091956635956 : Int) * 139924321585208717317964379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH5)) = q11EdgeEndpoint0082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P00LogY ^ 2) 4 1 q11EdgeEndpoint0082P00LogH5 q11EdgeEndpoint0082P00LogH4 q11EdgeEndpoint0082P00LogH5_exact hBridge32
theorem q11EdgeEndpoint0082P00LogH3_exact : hsum (q11EdgeEndpoint0082P00LogY ^ 2) 3 3 = q11EdgeEndpoint0082P00LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge8 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P00LogH3 = N3.frac (198638543581581670931752819038209336639546016612959) (1384360711086528719123678741891143613290846729191813) := by simp only [q11EdgeEndpoint0082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P00LogH4 = N3.frac (15618987510208091956635956) (139924321585208717317964379) := by simp only [q11EdgeEndpoint0082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (139924321585208717317964379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (197765815869504102731954105984449087612978104170259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7982296378569262861225 : Int) * (15618987510208091956635956 : Int) * (197765815869504102731954105984449087612978104170259 : Int) = (124675387439652599971244721965749860938273206100 : Int) * 1413376985709178962807721 * 139924321585208717317964379 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH4) = N3.frac (124675387439652599971244721965749860938273206100) (197765815869504102731954105984449087612978104170259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (197765815869504102731954105984449087612978104170259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1384360711086528719123678741891143613290846729191813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 197765815869504102731954105984449087612978104170259 + (124675387439652599971244721965749860938273206100 : Int) * 7) * (1384360711086528719123678741891143613290846729191813 : Int) = (198638543581581670931752819038209336639546016612959 : Int) * 7 * 197765815869504102731954105984449087612978104170259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH4)) = N3.frac (198638543581581670931752819038209336639546016612959) (1384360711086528719123678741891143613290846729191813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1384360711086528719123678741891143613290846729191813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1384360711086528719123678741891143613290846729191813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (198638543581581670931752819038209336639546016612959 : Int) * 1384360711086528719123678741891143613290846729191813 = (198638543581581670931752819038209336639546016612959 : Int) * 1384360711086528719123678741891143613290846729191813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH4)) = q11EdgeEndpoint0082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P00LogY ^ 2) 3 2 q11EdgeEndpoint0082P00LogH4 q11EdgeEndpoint0082P00LogH3 q11EdgeEndpoint0082P00LogH4_exact hBridge32
theorem q11EdgeEndpoint0082P00LogH2_exact : hsum (q11EdgeEndpoint0082P00LogY ^ 2) 2 4 = q11EdgeEndpoint0082P00LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge8 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P00LogH2 = N3.frac (1964551527605071188716333131722567930954815847745574080831369285306414462048) (9783117844848467641955202247267699308450734699739123213020230265938231940865) := by simp only [q11EdgeEndpoint0082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P00LogH3 = N3.frac (198638543581581670931752819038209336639546016612959) (1384360711086528719123678741891143613290846729191813) := by simp only [q11EdgeEndpoint0082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1384360711086528719123678741891143613290846729191813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1956623568969693528391040449453539861690146939947824642604046053187646388173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7982296378569262861225 : Int) * (198638543581581670931752819038209336639546016612959 : Int) * (1956623568969693528391040449453539861690146939947824642604046053187646388173 : Int) = (1585591727075532065058536453805613852933781559549887645464646423753614775 : Int) * 1413376985709178962807721 * 1384360711086528719123678741891143613290846729191813 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH3) = N3.frac (1585591727075532065058536453805613852933781559549887645464646423753614775) (1956623568969693528391040449453539861690146939947824642604046053187646388173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1956623568969693528391040449453539861690146939947824642604046053187646388173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9783117844848467641955202247267699308450734699739123213020230265938231940865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1956623568969693528391040449453539861690146939947824642604046053187646388173 + (1585591727075532065058536453805613852933781559549887645464646423753614775 : Int) * 5) * (9783117844848467641955202247267699308450734699739123213020230265938231940865 : Int) = (1964551527605071188716333131722567930954815847745574080831369285306414462048 : Int) * 5 * 1956623568969693528391040449453539861690146939947824642604046053187646388173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH3)) = N3.frac (1964551527605071188716333131722567930954815847745574080831369285306414462048) (9783117844848467641955202247267699308450734699739123213020230265938231940865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9783117844848467641955202247267699308450734699739123213020230265938231940865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9783117844848467641955202247267699308450734699739123213020230265938231940865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1964551527605071188716333131722567930954815847745574080831369285306414462048 : Int) * 9783117844848467641955202247267699308450734699739123213020230265938231940865 = (1964551527605071188716333131722567930954815847745574080831369285306414462048 : Int) * 9783117844848467641955202247267699308450734699739123213020230265938231940865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH3)) = q11EdgeEndpoint0082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P00LogY ^ 2) 2 3 q11EdgeEndpoint0082P00LogH3 q11EdgeEndpoint0082P00LogH2 q11EdgeEndpoint0082P00LogH3_exact hBridge32
theorem q11EdgeEndpoint0082P00LogH1_exact : hsum (q11EdgeEndpoint0082P00LogY ^ 2) 1 5 = q11EdgeEndpoint0082P00LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge8 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P00LogH1 = N3.frac (924951900534836690857019943943344614453231958692124950365429957594080059934228448781716414306485671) (2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733) := by simp only [q11EdgeEndpoint0082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P00LogH2 = N3.frac (1964551527605071188716333131722567930954815847745574080831369285306414462048) (9783117844848467641955202247267699308450734699739123213020230265938231940865) := by simp only [q11EdgeEndpoint0082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9783117844848467641955202247267699308450734699739123213020230265938231940865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7982296378569262861225 : Int) * (1964551527605071188716333131722567930954815847745574080831369285306414462048 : Int) * (2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 : Int) = (3136326508862934597550189564699784525914846891279252433326307548393221097332136341931032730657760 : Int) * 1413376985709178962807721 * 9783117844848467641955202247267699308450734699739123213020230265938231940865 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH2) = N3.frac (3136326508862934597550189564699784525914846891279252433326307548393221097332136341931032730657760) (2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 + (3136326508862934597550189564699784525914846891279252433326307548393221097332136341931032730657760 : Int) * 3) * (2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 : Int) = (924951900534836690857019943943344614453231958692124950365429957594080059934228448781716414306485671 : Int) * 3 * 2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH2)) = N3.frac (924951900534836690857019943943344614453231958692124950365429957594080059934228448781716414306485671) (2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (924951900534836690857019943943344614453231958692124950365429957594080059934228448781716414306485671 : Int) * 2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 = (924951900534836690857019943943344614453231958692124950365429957594080059934228448781716414306485671 : Int) * 2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH2)) = q11EdgeEndpoint0082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P00LogY ^ 2) 1 4 q11EdgeEndpoint0082P00LogH2 q11EdgeEndpoint0082P00LogH1 q11EdgeEndpoint0082P00LogH2_exact hBridge32
theorem q11EdgeEndpoint0082P00LogH0_exact : hsum (q11EdgeEndpoint0082P00LogY ^ 2) 0 6 = q11EdgeEndpoint0082P00LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge8 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P00LogH0 = N3.frac (3916001992395811919942278256497472769430241998019727471299123889139877187197747013384151201724316918755778213411400958309468) (3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493) := by simp only [q11EdgeEndpoint0082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P00LogH1 = N3.frac (924951900534836690857019943943344614453231958692124950365429957594080059934228448781716414306485671) (2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733) := by simp only [q11EdgeEndpoint0082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7982296378569262861225 : Int) * (924951900534836690857019943943344614453231958692124950365429957594080059934228448781716414306485671 : Int) * (3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 : Int) = (7383240205989983945643458756838100723821917378781835922179091385036154623642351096974731818608081205006857195147924006975 : Int) * 1413376985709178962807721 * 2765446722077921268778409263135934489781951335402537093796310950137060516510688937319356144727483733 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH1) = N3.frac (7383240205989983945643458756838100723821917378781835922179091385036154623642351096974731818608081205006857195147924006975) (3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 + (7383240205989983945643458756838100723821917378781835922179091385036154623642351096974731818608081205006857195147924006975 : Int) * 1) * (3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 : Int) = (3916001992395811919942278256497472769430241998019727471299123889139877187197747013384151201724316918755778213411400958309468 : Int) * 1 * 3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH1)) = N3.frac (3916001992395811919942278256497472769430241998019727471299123889139877187197747013384151201724316918755778213411400958309468) (3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3916001992395811919942278256497472769430241998019727471299123889139877187197747013384151201724316918755778213411400958309468 : Int) * 3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 = (3916001992395811919942278256497472769430241998019727471299123889139877187197747013384151201724316918755778213411400958309468 : Int) * 3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P00LogY ^ 2) * q11EdgeEndpoint0082P00LogH1)) = q11EdgeEndpoint0082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P00LogY ^ 2) 0 5 q11EdgeEndpoint0082P00LogH1 q11EdgeEndpoint0082P00LogH0 q11EdgeEndpoint0082P00LogH1_exact hBridge32
theorem q11EdgeEndpoint0082P00LogP0_exact : (q11EdgeEndpoint0082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P00LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P00LogP1_exact : (q11EdgeEndpoint0082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P00LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogP1 = N3.frac (7982296378569262861225) (1413376985709178962807721) := by simp only [q11EdgeEndpoint0082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge10 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7982296378569262861225 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1 * 1413376985709178962807721 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00LogP0 * (q11EdgeEndpoint0082P00LogY ^ 2)) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7982296378569262861225 : Int) * 1413376985709178962807721 = (7982296378569262861225 : Int) * 1413376985709178962807721 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P00LogP0 * (q11EdgeEndpoint0082P00LogY ^ 2)) = q11EdgeEndpoint0082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P00LogY ^ 2) 0 q11EdgeEndpoint0082P00LogP0 q11EdgeEndpoint0082P00LogP1 q11EdgeEndpoint0082P00LogP0_exact hBridge19
theorem q11EdgeEndpoint0082P00LogP2_exact : (q11EdgeEndpoint0082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P00LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogP2 = N3.frac (63717055475319968634896528491270073608500625) (1997634503732364674060142484691404925383617213841) := by simp only [q11EdgeEndpoint0082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P00LogP1 = N3.frac (7982296378569262861225) (1413376985709178962807721) := by simp only [q11EdgeEndpoint0082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge10 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge9.trans hBridge8
  have hInt11 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1997634503732364674060142484691404925383617213841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7982296378569262861225 : Int) * (7982296378569262861225 : Int) * (1997634503732364674060142484691404925383617213841 : Int) = (63717055475319968634896528491270073608500625 : Int) * 1413376985709178962807721 * 1413376985709178962807721 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00LogP1 * (q11EdgeEndpoint0082P00LogY ^ 2)) = N3.frac (63717055475319968634896528491270073608500625) (1997634503732364674060142484691404925383617213841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1997634503732364674060142484691404925383617213841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1997634503732364674060142484691404925383617213841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (63717055475319968634896528491270073608500625 : Int) * 1997634503732364674060142484691404925383617213841 = (63717055475319968634896528491270073608500625 : Int) * 1997634503732364674060142484691404925383617213841 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P00LogP1 * (q11EdgeEndpoint0082P00LogY ^ 2)) = q11EdgeEndpoint0082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P00LogY ^ 2) 1 q11EdgeEndpoint0082P00LogP1 q11EdgeEndpoint0082P00LogP2 q11EdgeEndpoint0082P00LogP1_exact hBridge19
theorem q11EdgeEndpoint0082P00LogP3_exact : (q11EdgeEndpoint0082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P00LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogP3 = N3.frac (508608421173743407334120861498117368375688063484827676269700765625) (2823410633433901195369466738028196048614930649275360234637873092622866361) := by simp only [q11EdgeEndpoint0082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P00LogP2 = N3.frac (63717055475319968634896528491270073608500625) (1997634503732364674060142484691404925383617213841) := by simp only [q11EdgeEndpoint0082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge10 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge9.trans hBridge8
  have hInt11 : (1997634503732364674060142484691404925383617213841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2823410633433901195369466738028196048614930649275360234637873092622866361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (63717055475319968634896528491270073608500625 : Int) * (7982296378569262861225 : Int) * (2823410633433901195369466738028196048614930649275360234637873092622866361 : Int) = (508608421173743407334120861498117368375688063484827676269700765625 : Int) * 1997634503732364674060142484691404925383617213841 * 1413376985709178962807721 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00LogP2 * (q11EdgeEndpoint0082P00LogY ^ 2)) = N3.frac (508608421173743407334120861498117368375688063484827676269700765625) (2823410633433901195369466738028196048614930649275360234637873092622866361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2823410633433901195369466738028196048614930649275360234637873092622866361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2823410633433901195369466738028196048614930649275360234637873092622866361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (508608421173743407334120861498117368375688063484827676269700765625 : Int) * 2823410633433901195369466738028196048614930649275360234637873092622866361 = (508608421173743407334120861498117368375688063484827676269700765625 : Int) * 2823410633433901195369466738028196048614930649275360234637873092622866361 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P00LogP2 * (q11EdgeEndpoint0082P00LogY ^ 2)) = q11EdgeEndpoint0082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P00LogY ^ 2) 2 q11EdgeEndpoint0082P00LogP2 q11EdgeEndpoint0082P00LogP3 q11EdgeEndpoint0082P00LogP2_exact hBridge19
theorem q11EdgeEndpoint0082P00LogP4_exact : (q11EdgeEndpoint0082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P00LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogP4 = N3.frac (4059863158445002394145026633453664214590526805485185535989241419961622298864260625390625) (3990543610502050892898137464842618311373667150653011679359756060803839129164053300605131521973281) := by simp only [q11EdgeEndpoint0082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P00LogP3 = N3.frac (508608421173743407334120861498117368375688063484827676269700765625) (2823410633433901195369466738028196048614930649275360234637873092622866361) := by simp only [q11EdgeEndpoint0082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge10 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge9.trans hBridge8
  have hInt11 : (2823410633433901195369466738028196048614930649275360234637873092622866361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3990543610502050892898137464842618311373667150653011679359756060803839129164053300605131521973281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (508608421173743407334120861498117368375688063484827676269700765625 : Int) * (7982296378569262861225 : Int) * (3990543610502050892898137464842618311373667150653011679359756060803839129164053300605131521973281 : Int) = (4059863158445002394145026633453664214590526805485185535989241419961622298864260625390625 : Int) * 2823410633433901195369466738028196048614930649275360234637873092622866361 * 1413376985709178962807721 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00LogP3 * (q11EdgeEndpoint0082P00LogY ^ 2)) = N3.frac (4059863158445002394145026633453664214590526805485185535989241419961622298864260625390625) (3990543610502050892898137464842618311373667150653011679359756060803839129164053300605131521973281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3990543610502050892898137464842618311373667150653011679359756060803839129164053300605131521973281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3990543610502050892898137464842618311373667150653011679359756060803839129164053300605131521973281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4059863158445002394145026633453664214590526805485185535989241419961622298864260625390625 : Int) * 3990543610502050892898137464842618311373667150653011679359756060803839129164053300605131521973281 = (4059863158445002394145026633453664214590526805485185535989241419961622298864260625390625 : Int) * 3990543610502050892898137464842618311373667150653011679359756060803839129164053300605131521973281 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P00LogP3 * (q11EdgeEndpoint0082P00LogY ^ 2)) = q11EdgeEndpoint0082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P00LogY ^ 2) 3 q11EdgeEndpoint0082P00LogP3 q11EdgeEndpoint0082P00LogP4 q11EdgeEndpoint0082P00LogP3_exact hBridge19
theorem q11EdgeEndpoint0082P00LogP5_exact : (q11EdgeEndpoint0082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P00LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogP5 = N3.frac (32407030987142312040743542087623690539917839066794502717655466176094455356772856043247831844160225070791015625) (5640142499552412606055750068889804716748080924445808997657929001089236699241132268812664458738396590982354049374102502601) := by simp only [q11EdgeEndpoint0082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P00LogP4 = N3.frac (4059863158445002394145026633453664214590526805485185535989241419961622298864260625390625) (3990543610502050892898137464842618311373667150653011679359756060803839129164053300605131521973281) := by simp only [q11EdgeEndpoint0082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge10 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge9.trans hBridge8
  have hInt11 : (3990543610502050892898137464842618311373667150653011679359756060803839129164053300605131521973281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5640142499552412606055750068889804716748080924445808997657929001089236699241132268812664458738396590982354049374102502601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4059863158445002394145026633453664214590526805485185535989241419961622298864260625390625 : Int) * (7982296378569262861225 : Int) * (5640142499552412606055750068889804716748080924445808997657929001089236699241132268812664458738396590982354049374102502601 : Int) = (32407030987142312040743542087623690539917839066794502717655466176094455356772856043247831844160225070791015625 : Int) * 3990543610502050892898137464842618311373667150653011679359756060803839129164053300605131521973281 * 1413376985709178962807721 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00LogP4 * (q11EdgeEndpoint0082P00LogY ^ 2)) = N3.frac (32407030987142312040743542087623690539917839066794502717655466176094455356772856043247831844160225070791015625) (5640142499552412606055750068889804716748080924445808997657929001089236699241132268812664458738396590982354049374102502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5640142499552412606055750068889804716748080924445808997657929001089236699241132268812664458738396590982354049374102502601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5640142499552412606055750068889804716748080924445808997657929001089236699241132268812664458738396590982354049374102502601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32407030987142312040743542087623690539917839066794502717655466176094455356772856043247831844160225070791015625 : Int) * 5640142499552412606055750068889804716748080924445808997657929001089236699241132268812664458738396590982354049374102502601 = (32407030987142312040743542087623690539917839066794502717655466176094455356772856043247831844160225070791015625 : Int) * 5640142499552412606055750068889804716748080924445808997657929001089236699241132268812664458738396590982354049374102502601 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P00LogP4 * (q11EdgeEndpoint0082P00LogY ^ 2)) = q11EdgeEndpoint0082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P00LogY ^ 2) 4 q11EdgeEndpoint0082P00LogP4 q11EdgeEndpoint0082P00LogP5 q11EdgeEndpoint0082P00LogP4_exact hBridge19
theorem q11EdgeEndpoint0082P00LogP6_exact : (q11EdgeEndpoint0082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P00LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082P00LogP6 = N3.frac (258682526088847961156920833171504581169020902938308253257034906815493870179415405914987123699587518131624235649517377978711181640625) (7971647604987623186543395750720320498358838324329080318102591675487170891384205136509584948557348828096939827720750970123636795575678927665382321) := by simp only [q11EdgeEndpoint0082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P00LogP5 = N3.frac (32407030987142312040743542087623690539917839066794502717655466176094455356772856043247831844160225070791015625) (5640142499552412606055750068889804716748080924445808997657929001089236699241132268812664458738396590982354049374102502601) := by simp only [q11EdgeEndpoint0082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge10 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge9.trans hBridge8
  have hInt11 : (5640142499552412606055750068889804716748080924445808997657929001089236699241132268812664458738396590982354049374102502601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7971647604987623186543395750720320498358838324329080318102591675487170891384205136509584948557348828096939827720750970123636795575678927665382321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32407030987142312040743542087623690539917839066794502717655466176094455356772856043247831844160225070791015625 : Int) * (7982296378569262861225 : Int) * (7971647604987623186543395750720320498358838324329080318102591675487170891384205136509584948557348828096939827720750970123636795575678927665382321 : Int) = (258682526088847961156920833171504581169020902938308253257034906815493870179415405914987123699587518131624235649517377978711181640625 : Int) * 5640142499552412606055750068889804716748080924445808997657929001089236699241132268812664458738396590982354049374102502601 * 1413376985709178962807721 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00LogP5 * (q11EdgeEndpoint0082P00LogY ^ 2)) = N3.frac (258682526088847961156920833171504581169020902938308253257034906815493870179415405914987123699587518131624235649517377978711181640625) (7971647604987623186543395750720320498358838324329080318102591675487170891384205136509584948557348828096939827720750970123636795575678927665382321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7971647604987623186543395750720320498358838324329080318102591675487170891384205136509584948557348828096939827720750970123636795575678927665382321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7971647604987623186543395750720320498358838324329080318102591675487170891384205136509584948557348828096939827720750970123636795575678927665382321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (258682526088847961156920833171504581169020902938308253257034906815493870179415405914987123699587518131624235649517377978711181640625 : Int) * 7971647604987623186543395750720320498358838324329080318102591675487170891384205136509584948557348828096939827720750970123636795575678927665382321 = (258682526088847961156920833171504581169020902938308253257034906815493870179415405914987123699587518131624235649517377978711181640625 : Int) * 7971647604987623186543395750720320498358838324329080318102591675487170891384205136509584948557348828096939827720750970123636795575678927665382321 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P00LogP5 * (q11EdgeEndpoint0082P00LogY ^ 2)) = q11EdgeEndpoint0082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P00LogY ^ 2) 5 q11EdgeEndpoint0082P00LogP5 q11EdgeEndpoint0082P00LogP6 q11EdgeEndpoint0082P00LogP5_exact hBridge19
def q11EdgeEndpoint0082P00LogPositive : QI := ⟨((422454448111 : Rat) / 274877906944), ((844908896223 : Rat) / 549755813888)⟩
theorem q11EdgeEndpoint0082P00LogPositive_exact : logPos q11EdgeEndpoint0082P00LogArgument q11EdgeEndpoint0082P00LogK = q11EdgeEndpoint0082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082P00LogArgument q11EdgeEndpoint0082P00LogK q11EdgeEndpoint0082P00LogDown q11EdgeEndpoint0082P00LogUp q11EdgeEndpoint0082P00LogY q11EdgeEndpoint0082P00LogH0 q11EdgeEndpoint0082P00LogP6 q11EdgeEndpoint0082P00LogPositive
    q11EdgeEndpoint0082P00LogDown_exact q11EdgeEndpoint0082P00LogUp_exact q11EdgeEndpoint0082P00LogY_exact q11EdgeEndpoint0082P00LogH0_exact q11EdgeEndpoint0082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P00LogDown = N3.frac (639099511923) (549755813888) := by simp only [q11EdgeEndpoint0082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P00LogUp = N3.frac (1278199023847) (1099511627776) := by simp only [q11EdgeEndpoint0082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P00LogY = N3.frac (89343698035) (1188855325811) := by simp only [q11EdgeEndpoint0082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P00LogH0 = N3.frac (3916001992395811919942278256497472769430241998019727471299123889139877187197747013384151201724316918755778213411400958309468) (3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493) := by simp only [q11EdgeEndpoint0082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082P00LogP6 = N3.frac (258682526088847961156920833171504581169020902938308253257034906815493870179415405914987123699587518131624235649517377978711181640625) (7971647604987623186543395750720320498358838324329080318102591675487170891384205136509584948557348828096939827720750970123636795575678927665382321) := by simp only [q11EdgeEndpoint0082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (639099511923 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1188855325811 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1188855325811 ≤ (89343698035 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpoint0082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (89343698035 : Int) * (3916001992395811919942278256497472769430241998019727471299123889139877187197747013384151201724316918755778213411400958309468 : Int) * (4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823 : Int) = (349870099513069786373976503178456483852610720068049599168743053911368003289980676996116708421639742105957876610459994445510733073495380 : Int) * 1188855325811 * 3908618752189821935996634797740634668706420080640945635376944797754841032574104662287176469905708837550771356216253034302493 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogH0) = N3.frac (349870099513069786373976503178456483852610720068049599168743053911368003289980676996116708421639742105957876610459994445510733073495380) (4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (349870099513069786373976503178456483852610720068049599168743053911368003289980676996116708421639742105957876610459994445510733073495380 : Int) * (4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823 : Int) = (699740199026139572747953006356912967705221440136099198337486107822736006579961353992233416843279484211915753220919988891021466146990760 : Int) * 1 * 4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogH0)) = N3.frac (699740199026139572747953006356912967705221440136099198337486107822736006579961353992233416843279484211915753220919988891021466146990760) (4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7971647604987623186543395750720320498358838324329080318102591675487170891384205136509584948557348828096939827720750970123636795575678927665382321 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9477135710678038592060546786112919564014738626861722069559844147684796932227204490344362345341528615445566429977015604111930549556351774857155200818334387331 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (89343698035 : Int) * (258682526088847961156920833171504581169020902938308253257034906815493870179415405914987123699587518131624235649517377978711181640625 : Int) * (9477135710678038592060546786112919564014738626861722069559844147684796932227204490344362345341528615445566429977015604111930549556351774857155200818334387331 : Int) = (23111653497813041822629344169275516666584150848723256812744831953977847796703181298895562460729139274006923093958162711614930470978035888671875 : Int) * 1188855325811 * 7971647604987623186543395750720320498358838324329080318102591675487170891384205136509584948557348828096939827720750970123636795575678927665382321 := by decide +kernel
  have hBridge31 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogP6) = N3.frac (23111653497813041822629344169275516666584150848723256812744831953977847796703181298895562460729139274006923093958162711614930470978035888671875) (9477135710678038592060546786112919564014738626861722069559844147684796932227204490344362345341528615445566429977015604111930549556351774857155200818334387331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1188855325811 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (89343698035 : Int) * (89343698035 : Int) * (1413376985709178962807721 : Int) = (7982296378569262861225 : Int) * 1188855325811 * 1188855325811 := by decide +kernel
  have hBridge36 : (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) = N3.frac (7982296378569262861225) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpoint0082P00LogY ^ 2) = (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogY) := pow_two q11EdgeEndpoint0082P00LogY
  have hBridge38 : (q11EdgeEndpoint0082P00LogY ^ 2) = N3.frac (7982296378569262861225) (1413376985709178962807721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1413376985709178962807721 - (7982296378569262861225 : Int) * 1) * (1413376985709178962807721 : Int) = (1405394689330609699946496 : Int) * 1 * 1413376985709178962807721 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpoint0082P00LogY ^ 2)) = N3.frac (1405394689330609699946496) (1413376985709178962807721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9477135710678038592060546786112919564014738626861722069559844147684796932227204490344362345341528615445566429977015604111930549556351774857155200818334387331 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1413376985709178962807721 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9423611911417505994437051343112717292712662888944460392766970345083972095796606912527427617640830159350425290447340119886222894366246422093335124045889273856 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1405394689330609699946496 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (23111653497813041822629344169275516666584150848723256812744831953977847796703181298895562460729139274006923093958162711614930470978035888671875 : Int) * 1413376985709178962807721 * (9423611911417505994437051343112717292712662888944460392766970345083972095796606912527427617640830159350425290447340119886222894366246422093335124045889273856 : Int) = (23111653497813041822629344169275516666584150848723256812744831953977847796703181298895562460729139274006923093958162711614930470978035888671875 : Int) * 9477135710678038592060546786112919564014738626861722069559844147684796932227204490344362345341528615445566429977015604111930549556351774857155200818334387331 * (1405394689330609699946496 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P00LogY ^ 2))) = N3.frac (23111653497813041822629344169275516666584150848723256812744831953977847796703181298895562460729139274006923093958162711614930470978035888671875) (9423611911417505994437051343112717292712662888944460392766970345083972095796606912527427617640830159350425290447340119886222894366246422093335124045889273856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (9423611911417505994437051343112717292712662888944460392766970345083972095796606912527427617640830159350425290447340119886222894366246422093335124045889273856 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4711805955708752997218525671556358646356331444472230196383485172541986047898303456263713808820415079675212645223670059943111447183123211046667562022944636928 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (23111653497813041822629344169275516666584150848723256812744831953977847796703181298895562460729139274006923093958162711614930470978035888671875 : Int) * (4711805955708752997218525671556358646356331444472230196383485172541986047898303456263713808820415079675212645223670059943111447183123211046667562022944636928 : Int) = (23111653497813041822629344169275516666584150848723256812744831953977847796703181298895562460729139274006923093958162711614930470978035888671875 : Int) * 1 * 9423611911417505994437051343112717292712662888944460392766970345083972095796606912527427617640830159350425290447340119886222894366246422093335124045889273856 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P00LogY ^ 2)))) = N3.frac (23111653497813041822629344169275516666584150848723256812744831953977847796703181298895562460729139274006923093958162711614930470978035888671875) (4711805955708752997218525671556358646356331444472230196383485172541986047898303456263713808820415079675212645223670059943111447183123211046667562022944636928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeEndpoint0082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeEndpoint0082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeEndpoint0082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeEndpoint0082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1278199023847 : Int) * 549755813888 - (639099511923 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeEndpoint0082P00LogUp - q11EdgeEndpoint0082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1278199023846 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (639099511923 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1278199023846 : Int) = (1 : Int) * 1099511627776 * (639099511923 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpoint0082P00LogUp - q11EdgeEndpoint0082P00LogDown) / q11EdgeEndpoint0082P00LogDown) = N3.frac (1) (1278199023846) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4711805955708752997218525671556358646356331444472230196383485172541986047898303456263713808820415079675212645223670059943111447183123211046667562022944636928 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((699740199026139572747953006356912967705221440136099198337486107822736006579961353992233416843279484211915753220919988891021466146990760 : Int) * 4711805955708752997218525671556358646356331444472230196383485172541986047898303456263713808820415079675212645223670059943111447183123211046667562022944636928 - (23111653497813041822629344169275516666584150848723256812744831953977847796703181298895562460729139274006923093958162711614930470978035888671875 : Int) * 4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823) * (1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368 : Int) = (163901859937074732033581286429209484387096454199519673703407970385161167018842012505089823771583283865507716676959200093390065514231274278872070497316951193035 : Int) * 4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823 * 4711805955708752997218525671556358646356331444472230196383485172541986047898303456263713808820415079675212645223670059943111447183123211046667562022944636928 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P00LogY ^ 2))))) = N3.frac (163901859937074732033581286429209484387096454199519673703407970385161167018842012505089823771583283865507716676959200093390065514231274278872070497316951193035) (1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpoint0082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (519002521404610606364001956047782348302990228497068965608875787190055264026884125898798890036352101995932636760076419757298824453020792842760184682512384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((163901859937074732033581286429209484387096454199519673703407970385161167018842012505089823771583283865507716676959200093390065514231274278872070497316951193035 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368) * (519002521404610606364001956047782348302990228497068965608875787190055264026884125898798890036352101995932636760076419757298824453020792842760184682512384000000000000000000000 : Int) = (797644765946818355827034487687000106706849989423480533711953920607047189765804051453391130489331154083567637923055985015248038625195041125035083244685480801988186041243874631 : Int) * 1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P00LogY ^ 2))))) + ((q11EdgeEndpoint0082P00LogK : Rat) * L2.lo)) = N3.frac (797644765946818355827034487687000106706849989423480533711953920607047189765804051453391130489331154083567637923055985015248038625195041125035083244685480801988186041243874631) (519002521404610606364001956047782348302990228497068965608875787190055264026884125898798890036352101995932636760076419757298824453020792842760184682512384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4711805955708752997218525671556358646356331444472230196383485172541986047898303456263713808820415079675212645223670059943111447183123211046667562022944636928 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((699740199026139572747953006356912967705221440136099198337486107822736006579961353992233416843279484211915753220919988891021466146990760 : Int) * 4711805955708752997218525671556358646356331444472230196383485172541986047898303456263713808820415079675212645223670059943111447183123211046667562022944636928 + (23111653497813041822629344169275516666584150848723256812744831953977847796703181298895562460729139274006923093958162711614930470978035888671875 : Int) * 4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823) * (1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368 : Int) = (163901859937085409617497276054531539144102659488219635581100080529808655131204750270771900641343373615364573539303791291859474185404040376749662349897517599285 : Int) * 4646782220105615027437354051467522315738893090877824317053196115332593037083398862285035306577004316515324351948839841269307674644546823 * 4711805955708752997218525671556358646356331444472230196383485172541986047898303456263713808820415079675212645223670059943111447183123211046667562022944636928 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P00LogY ^ 2))))) = N3.frac (163901859937085409617497276054531539144102659488219635581100080529808655131204750270771900641343373615364573539303791291859474185404040376749662349897517599285) (1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1278199023846 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((163901859937085409617497276054531539144102659488219635581100080529808655131204750270771900641343373615364573539303791291859474185404040376749662349897517599285 : Int) * 1278199023846 + (1 : Int) * 1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368) * (1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368 : Int) = (163901859937936941464622092703440747819935240145382248142190666615072740993930200137743655877099654552834592408427381724902787720695496700639161529823947491893 : Int) * 1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368 * 1278199023846 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P00LogY ^ 2))))) + ((q11EdgeEndpoint0082P00LogUp - q11EdgeEndpoint0082P00LogDown) / q11EdgeEndpoint0082P00LogDown)) = N3.frac (163901859937936941464622092703440747819935240145382248142190666615072740993930200137743655877099654552834592408427381724902787720695496700639161529823947491893) (1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpoint0082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (519002521404610606364001956047782348302990228497068965608875787190055264026884125898798890036352101995932636760076419757298824453020792842760184682512384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((163901859937936941464622092703440747819935240145382248142190666615072740993930200137743655877099654552834592408427381724902787720695496700639161529823947491893 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368) * (519002521404610606364001956047782348302990228497068965608875787190055264026884125898798890036352101995932636760076419757298824453020792842760184682512384000000000000000000000 : Int) = (797644765947229489322945924066322495984095389282966928657765822346767412394310405681586430429271314302817702539804419748792707990390104711013023098880884483915657399378430649 : Int) * 1088427175768721942357479430129518847308312563673085175364585074857198777064508098396917889837515883404974121046667783846858744299301461751780206827300211130368 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P00LogY ^ 2))))) + ((q11EdgeEndpoint0082P00LogUp - q11EdgeEndpoint0082P00LogDown) / q11EdgeEndpoint0082P00LogDown)) + ((q11EdgeEndpoint0082P00LogK : Rat) * L2.hi)) = N3.frac (797644765947229489322945924066322495984095389282966928657765822346767412394310405681586430429271314302817702539804419748792707990390104711013023098880884483915657399378430649) (519002521404610606364001956047782348302990228497068965608875787190055264026884125898798890036352101995932636760076419757298824453020792842760184682512384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (519002521404610606364001956047782348302990228497068965608875787190055264026884125898798890036352101995932636760076419757298824453020792842760184682512384000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1689817792444 : Int) * 519002521404610606364001956047782348302990228497068965608875787190055264026884125898798890036352101995932636760076419757298824453020792842760184682512384000000000000000000000 ≤ (797644765946818355827034487687000106706849989423480533711953920607047189765804051453391130489331154083567637923055985015248038625195041125035083244685480801988186041243874631 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (797644765946818355827034487687000106706849989423480533711953920607047189765804051453391130489331154083567637923055985015248038625195041125035083244685480801988186041243874631 : Int) * 1099511627776 < ((1689817792444 : Int)+1) * 519002521404610606364001956047782348302990228497068965608875787190055264026884125898798890036352101995932636760076419757298824453020792842760184682512384000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P00LogY ^ 2))))) + ((q11EdgeEndpoint0082P00LogK : Rat) * L2.lo))) = N3.frac (1689817792444) 1099511627776 := root129_rdn_cert (1689817792444 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (519002521404610606364001956047782348302990228497068965608875787190055264026884125898798890036352101995932636760076419757298824453020792842760184682512384000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1689817792446 : Int)-1) * 519002521404610606364001956047782348302990228497068965608875787190055264026884125898798890036352101995932636760076419757298824453020792842760184682512384000000000000000000000 < (797644765947229489322945924066322495984095389282966928657765822346767412394310405681586430429271314302817702539804419748792707990390104711013023098880884483915657399378430649 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (797644765947229489322945924066322495984095389282966928657765822346767412394310405681586430429271314302817702539804419748792707990390104711013023098880884483915657399378430649 : Int) * 1099511627776 ≤ (1689817792446 : Int) * 519002521404610606364001956047782348302990228497068965608875787190055264026884125898798890036352101995932636760076419757298824453020792842760184682512384000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P00LogY ^ 2))))) + ((q11EdgeEndpoint0082P00LogUp - q11EdgeEndpoint0082P00LogDown) / q11EdgeEndpoint0082P00LogDown)) + ((q11EdgeEndpoint0082P00LogK : Rat) * L2.hi))) = N3.frac (1689817792446) 1099511627776 := root129_rup_cert (1689817792446 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpoint0082P00LogPositive.lo = N3.frac (422454448111) (274877906944) := by simp only [q11EdgeEndpoint0082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpoint0082P00LogPositive.hi = N3.frac (844908896223) (549755813888) := by simp only [q11EdgeEndpoint0082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1689817792444 : Int) * 274877906944 = (422454448111 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P00LogY ^ 2))))) + ((q11EdgeEndpoint0082P00LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1689817792446 : Int) * 549755813888 = (844908896223 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P00LogY * q11EdgeEndpoint0082P00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P00LogY ^ 2))))) + ((q11EdgeEndpoint0082P00LogUp - q11EdgeEndpoint0082P00LogDown) / q11EdgeEndpoint0082P00LogDown)) + ((q11EdgeEndpoint0082P00LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpoint0082P00LogValue : QI := ⟨((422454448111 : Rat) / 274877906944), ((844908896223 : Rat) / 549755813888)⟩
theorem q11EdgeEndpoint0082P00LogValue_exact : logI q11EdgeEndpoint0082P00LogArgument = q11EdgeEndpoint0082P00LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082P00LogArgument q11EdgeEndpoint0082P00LogK q11EdgeEndpoint0082P00LogPositive q11EdgeEndpoint0082P00LogValue q11EdgeEndpoint0082P00LogK_exact q11EdgeEndpoint0082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P00LogArgument = N3.frac (29062881) (6250000) := by simp only [q11EdgeEndpoint0082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6250000 < (29062881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P00LogPositive.lo = N3.frac (422454448111) (274877906944) := by simp only [q11EdgeEndpoint0082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P00LogPositive.hi = N3.frac (844908896223) (549755813888) := by simp only [q11EdgeEndpoint0082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P00LogValue.lo = N3.frac (422454448111) (274877906944) := by simp only [q11EdgeEndpoint0082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P00LogValue.hi = N3.frac (844908896223) (549755813888) := by simp only [q11EdgeEndpoint0082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (422454448111 : Int) * 274877906944 = (422454448111 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P00LogPositive.lo = q11EdgeEndpoint0082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (844908896223 : Int) * 549755813888 = (844908896223 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P00LogPositive.hi = q11EdgeEndpoint0082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082P00AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082P00AtanArgument = q11EdgeEndpoint0082P00AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P00AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P00AtanArgument = q11EdgeEndpoint0082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P00AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082P00AtanMagnitude = q11EdgeEndpoint0082P00AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P00AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P00AtanMagnitude = q11EdgeEndpoint0082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P00AtanIndex_exact : atIdx q11EdgeEndpoint0082P00AtanReduced = q11EdgeEndpoint0082P00AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082P00AtanIndex]
theorem q11EdgeEndpoint0082P00AtanRatio_exact : (q11EdgeEndpoint0082P00AtanReduced - (q11EdgeEndpoint0082P00AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082P00AtanReduced * ((q11EdgeEndpoint0082P00AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082P00AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P00AtanReduced - ((q11EdgeEndpoint0082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P00AtanReduced * ((q11EdgeEndpoint0082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082P00AtanReduced * ((q11EdgeEndpoint0082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P00AtanReduced - ((q11EdgeEndpoint0082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P00AtanReduced * ((q11EdgeEndpoint0082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082P00AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P00AtanReduced - ((q11EdgeEndpoint0082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P00AtanReduced * ((q11EdgeEndpoint0082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082P00AtanDown_exact : rdn q11EdgeEndpoint0082P00AtanRatio = q11EdgeEndpoint0082P00AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082P00AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082P00AtanRatio) = q11EdgeEndpoint0082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082P00AtanUp_exact : rup q11EdgeEndpoint0082P00AtanRatio = q11EdgeEndpoint0082P00AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082P00AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P00AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082P00AtanRatio) = q11EdgeEndpoint0082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082P00AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082P00AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082P00AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082P00AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P00AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P00AtanH6_exact : hsum (-q11EdgeEndpoint0082P00AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082P00AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082P00AtanH5_exact : hsum (-q11EdgeEndpoint0082P00AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082P00AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH6)) = q11EdgeEndpoint0082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P00AtanDown ^ 2) 5 0 q11EdgeEndpoint0082P00AtanH6 q11EdgeEndpoint0082P00AtanH5 q11EdgeEndpoint0082P00AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082P00AtanH4_exact : hsum (-q11EdgeEndpoint0082P00AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082P00AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P00AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH5)) = q11EdgeEndpoint0082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P00AtanDown ^ 2) 4 1 q11EdgeEndpoint0082P00AtanH5 q11EdgeEndpoint0082P00AtanH4 q11EdgeEndpoint0082P00AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082P00AtanH3_exact : hsum (-q11EdgeEndpoint0082P00AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082P00AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P00AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P00AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH4)) = q11EdgeEndpoint0082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P00AtanDown ^ 2) 3 2 q11EdgeEndpoint0082P00AtanH4 q11EdgeEndpoint0082P00AtanH3 q11EdgeEndpoint0082P00AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082P00AtanH2_exact : hsum (-q11EdgeEndpoint0082P00AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082P00AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P00AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P00AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH3)) = q11EdgeEndpoint0082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P00AtanDown ^ 2) 2 3 q11EdgeEndpoint0082P00AtanH3 q11EdgeEndpoint0082P00AtanH2 q11EdgeEndpoint0082P00AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082P00AtanH1_exact : hsum (-q11EdgeEndpoint0082P00AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082P00AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P00AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P00AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH2)) = q11EdgeEndpoint0082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P00AtanDown ^ 2) 1 4 q11EdgeEndpoint0082P00AtanH2 q11EdgeEndpoint0082P00AtanH1 q11EdgeEndpoint0082P00AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082P00AtanH0_exact : hsum (-q11EdgeEndpoint0082P00AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082P00AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P00AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P00AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P00AtanDown ^ 2)) * q11EdgeEndpoint0082P00AtanH1)) = q11EdgeEndpoint0082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P00AtanDown ^ 2) 0 5 q11EdgeEndpoint0082P00AtanH1 q11EdgeEndpoint0082P00AtanH0 q11EdgeEndpoint0082P00AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082P00AtanP0_exact : (q11EdgeEndpoint0082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P00AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P00AtanP1_exact : (q11EdgeEndpoint0082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P00AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00AtanP0 * (q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P00AtanP0 * (q11EdgeEndpoint0082P00AtanDown ^ 2)) = q11EdgeEndpoint0082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P00AtanDown ^ 2) 0 q11EdgeEndpoint0082P00AtanP0 q11EdgeEndpoint0082P00AtanP1 q11EdgeEndpoint0082P00AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082P00AtanP2_exact : (q11EdgeEndpoint0082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P00AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P00AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00AtanP1 * (q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P00AtanP1 * (q11EdgeEndpoint0082P00AtanDown ^ 2)) = q11EdgeEndpoint0082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P00AtanDown ^ 2) 1 q11EdgeEndpoint0082P00AtanP1 q11EdgeEndpoint0082P00AtanP2 q11EdgeEndpoint0082P00AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082P00AtanP3_exact : (q11EdgeEndpoint0082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P00AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P00AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00AtanP2 * (q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P00AtanP2 * (q11EdgeEndpoint0082P00AtanDown ^ 2)) = q11EdgeEndpoint0082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P00AtanDown ^ 2) 2 q11EdgeEndpoint0082P00AtanP2 q11EdgeEndpoint0082P00AtanP3 q11EdgeEndpoint0082P00AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082P00AtanP4_exact : (q11EdgeEndpoint0082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P00AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P00AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00AtanP3 * (q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P00AtanP3 * (q11EdgeEndpoint0082P00AtanDown ^ 2)) = q11EdgeEndpoint0082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P00AtanDown ^ 2) 3 q11EdgeEndpoint0082P00AtanP3 q11EdgeEndpoint0082P00AtanP4 q11EdgeEndpoint0082P00AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082P00AtanP5_exact : (q11EdgeEndpoint0082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P00AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P00AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00AtanP4 * (q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P00AtanP4 * (q11EdgeEndpoint0082P00AtanDown ^ 2)) = q11EdgeEndpoint0082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P00AtanDown ^ 2) 4 q11EdgeEndpoint0082P00AtanP4 q11EdgeEndpoint0082P00AtanP5 q11EdgeEndpoint0082P00AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082P00AtanP6_exact : (q11EdgeEndpoint0082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P00AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082P00AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P00AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanDown) := pow_two q11EdgeEndpoint0082P00AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P00AtanP5 * (q11EdgeEndpoint0082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P00AtanP5 * (q11EdgeEndpoint0082P00AtanDown ^ 2)) = q11EdgeEndpoint0082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P00AtanDown ^ 2) 5 q11EdgeEndpoint0082P00AtanP5 q11EdgeEndpoint0082P00AtanP6 q11EdgeEndpoint0082P00AtanP5_exact hBridge19
def q11EdgeEndpoint0082P00AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P00AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P00AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P00AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082P00AtanSeries_exact : atser q11EdgeEndpoint0082P00AtanRatio = q11EdgeEndpoint0082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082P00AtanRatio q11EdgeEndpoint0082P00AtanDown q11EdgeEndpoint0082P00AtanUp q11EdgeEndpoint0082P00AtanH0 q11EdgeEndpoint0082P00AtanP6 q11EdgeEndpoint0082P00AtanSeries
    q11EdgeEndpoint0082P00AtanDown_exact q11EdgeEndpoint0082P00AtanUp_exact q11EdgeEndpoint0082P00AtanH0_exact q11EdgeEndpoint0082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P00AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P00AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P00AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanH0) - ((q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanH0) + ((q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082P00AtanUp - q11EdgeEndpoint0082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanH0) + ((q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P00AtanUp - q11EdgeEndpoint0082P00AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082P00AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082P00AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanH0) - ((q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanH0) + ((q11EdgeEndpoint0082P00AtanDown * q11EdgeEndpoint0082P00AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P00AtanUp - q11EdgeEndpoint0082P00AtanDown)) = q11EdgeEndpoint0082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082P00AtanShifted_exact : atanS q11EdgeEndpoint0082P00AtanReduced = q11EdgeEndpoint0082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082P00AtanReduced q11EdgeEndpoint0082P00AtanRatio q11EdgeEndpoint0082P00AtanIndex q11EdgeEndpoint0082P00AtanSeries q11EdgeEndpoint0082P00AtanShifted
    q11EdgeEndpoint0082P00AtanIndex_exact q11EdgeEndpoint0082P00AtanRatio_exact q11EdgeEndpoint0082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P00AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P00AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082P00AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082P00AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082P00AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082P00AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082P00AtanSeries.lo) = q11EdgeEndpoint0082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082P00AtanSeries.hi) = q11EdgeEndpoint0082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082P00AtanPositive_exact : atanP q11EdgeEndpoint0082P00AtanMagnitude = q11EdgeEndpoint0082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082P00AtanMagnitude q11EdgeEndpoint0082P00AtanReduced q11EdgeEndpoint0082P00AtanShifted q11EdgeEndpoint0082P00AtanPositive
    q11EdgeEndpoint0082P00AtanReduced_exact q11EdgeEndpoint0082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P00AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P00AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P00AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P00AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P00AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P00AtanShifted.lo = q11EdgeEndpoint0082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P00AtanShifted.hi = q11EdgeEndpoint0082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082P00AtanValue_exact : atanI q11EdgeEndpoint0082P00AtanArgument = q11EdgeEndpoint0082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082P00AtanArgument q11EdgeEndpoint0082P00AtanMagnitude q11EdgeEndpoint0082P00AtanPositive q11EdgeEndpoint0082P00AtanValue
    q11EdgeEndpoint0082P00AtanMagnitude_exact q11EdgeEndpoint0082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P00AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P00AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P00AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082P00AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082P00AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082P00AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082P00AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082P00AtanPositive.lo) = q11EdgeEndpoint0082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082P00AtanPositive.hi) = q11EdgeEndpoint0082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082P00 : EV := ⟨⟨((-137256332581 : Rat) / 274877906944), ((-34314083145 : Rat) / 68719476736)⟩, ⟨((422454448111 : Rat) / 549755813888), ((844908896223 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082P00AtU_exact : edge q11EdgeEndpoint0082P00U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P00 := by
  refine q11Edge082_exact q11EdgeEndpoint0082P00U q11EdgeEndpoint0082Y q11EdgeEndpoint0082P00LogArgument q11EdgeEndpoint0082P00AtanArgument q11EdgeEndpoint0082P00LogValue q11EdgeEndpoint0082P00AtanValue q11EdgeEndpoint0082P00
    q11EdgeEndpoint0082P00LogArgument_exact q11EdgeEndpoint0082P00AtanArgument_exact q11EdgeEndpoint0082P00LogValue_exact q11EdgeEndpoint0082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P00U = N3.frac (5391) (2500) := by simp only [q11EdgeEndpoint0082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (2500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 2500 ≤ (5391 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082P00LogValue.lo = N3.frac (422454448111) (274877906944) := by simp only [q11EdgeEndpoint0082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082P00LogValue.hi = N3.frac (844908896223) (549755813888) := by simp only [q11EdgeEndpoint0082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (422454448111 : Int) * (549755813888 : Int) = (422454448111 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.lo) = N3.frac (422454448111) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (844908896223 : Int) * (1099511627776 : Int) = (844908896223 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.hi) = N3.frac (844908896223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082P00AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082P00AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((422454448111 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127301365777 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.lo) - (1 : Rat)) = N3.frac (-127301365777) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5391 : Int) * (-127301365777 : Int) * (1374389534720000 : Int) = (-686281662903807 : Int) * 2500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.lo) - (1 : Rat))) = N3.frac (-686281662903807) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P00AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-686281662903807 : Int) * 1 + (0 : Int) * 1374389534720000) * (1374389534720000 : Int) = (-686281662903807 : Int) * 1374389534720000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P00AtanValue.lo)) = N3.frac (-686281662903807) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((844908896223 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254602731553 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.hi) - (1 : Rat)) = N3.frac (-254602731553) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (5391 : Int) * (-254602731553 : Int) * (2748779069440000 : Int) = (-1372563325802223 : Int) * 2500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1372563325802223) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P00AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1372563325802223 : Int) * 1 + (0 : Int) * 2748779069440000) * (2748779069440000 : Int) = (-1372563325802223 : Int) * 2748779069440000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P00AtanValue.hi)) = N3.frac (-1372563325802223) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374389534720000 : Nat) := by decide +kernel
  have hInt79 : (-549025330324 : Int) * 1374389534720000 ≤ (-686281662903807 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-686281662903807 : Int) * 1099511627776 < ((-549025330324 : Int)+1) * 1374389534720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P00AtanValue.lo))) = N3.frac (-549025330324) 1099511627776 := root129_rdn_cert (-549025330324 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748779069440000 : Nat) := by decide +kernel
  have hInt83 : ((-549025330320 : Int)-1) * 2748779069440000 < (-1372563325802223 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1372563325802223 : Int) * 1099511627776 ≤ (-549025330320 : Int) * 2748779069440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P00AtanValue.hi))) = N3.frac (-549025330320) 1099511627776 := root129_rup_cert (-549025330320 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082P00.g.lo = N3.frac (-137256332581) (274877906944) := by simp only [q11EdgeEndpoint0082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-549025330324 : Int) * 274877906944 = (-137256332581 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P00AtanValue.lo))) = q11EdgeEndpoint0082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082P00.g.hi = N3.frac (-34314083145) (68719476736) := by simp only [q11EdgeEndpoint0082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-549025330320 : Int) * 68719476736 = (-34314083145 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P00AtanValue.hi))) = q11EdgeEndpoint0082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082P00.l.lo = N3.frac (422454448111) (549755813888) := by simp only [q11EdgeEndpoint0082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (422454448111 : Int) * 549755813888 = (422454448111 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.lo) = q11EdgeEndpoint0082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082P00.l.hi = N3.frac (844908896223) (1099511627776) := by simp only [q11EdgeEndpoint0082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (844908896223 : Int) * 1099511627776 = (844908896223 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P00LogValue.hi) = q11EdgeEndpoint0082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082P00.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082P00AtanValue.lo = q11EdgeEndpoint0082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082P00.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082P00AtanValue.hi = q11EdgeEndpoint0082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082P00_exact : edge (q11EdgeEndpoint0082X - pinnedEdge 0) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P00 := by
  rw [q11EdgeEndpoint0082P00U_exact]
  exact q11EdgeEndpoint0082P00AtU_exact

end Li2Lean.P0.Q11Data
end
