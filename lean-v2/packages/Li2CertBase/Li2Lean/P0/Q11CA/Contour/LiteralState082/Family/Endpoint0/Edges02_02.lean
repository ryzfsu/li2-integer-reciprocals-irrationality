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

def q11EdgeEndpoint0082P02U : Rat := ((2383 : Rat) / 1250)
def q11EdgeEndpoint0082P02LogArgument : Rat := ((5678689 : Rat) / 1562500)
def q11EdgeEndpoint0082P02AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P02U_exact : q11EdgeEndpoint0082X - pinnedEdge 2 = q11EdgeEndpoint0082P02U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 32 - (16 : Int) * 625) * (1250 : Int) = (2383 : Int) * 625 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X - pinnedEdge 2) = N3.frac (2383) (1250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082P02U = N3.frac (2383) (1250) := by simp only [q11EdgeEndpoint0082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2383 : Int) * 1250 = (2383 : Int) * 1250 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X - pinnedEdge 2) = q11EdgeEndpoint0082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082P02LogArgument_exact : q11EdgeEndpoint0082P02U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082P02LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082P02U = N3.frac (2383) (1250) := by simp only [q11EdgeEndpoint0082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2383 : Int) * (2383 : Int) * (1562500 : Int) = (5678689 : Int) * 1250 * 1250 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02U * q11EdgeEndpoint0082P02U) = N3.frac (5678689) (1562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02U ^ 2) = (q11EdgeEndpoint0082P02U * q11EdgeEndpoint0082P02U) := pow_two q11EdgeEndpoint0082P02U
  have hBridge8 : (q11EdgeEndpoint0082P02U ^ 2) = N3.frac (5678689) (1562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpoint0082Y ^ 2) = (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) := pow_two q11EdgeEndpoint0082Y
  have hBridge16 : (q11EdgeEndpoint0082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((5678689 : Int) * 1 + (0 : Int) * 1562500) * (1562500 : Int) = (5678689 : Int) * 1562500 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082P02U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (5678689) (1562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082P02LogArgument = N3.frac (5678689) (1562500) := by simp only [q11EdgeEndpoint0082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5678689 : Int) * 1562500 = (5678689 : Int) * 1562500 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082P02U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082P02AtanArgument_exact : q11EdgeEndpoint0082P02U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P02AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082P02U = N3.frac (2383) (1250) := by simp only [q11EdgeEndpoint0082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082P02U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082P02U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082P02AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082P02U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082P02AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082P02LogK : Int := 2
def q11EdgeEndpoint0082P02LogDown : Rat := ((999005533763 : Rat) / 1099511627776)
def q11EdgeEndpoint0082P02LogUp : Rat := ((249751383441 : Rat) / 274877906944)
def q11EdgeEndpoint0082P02LogY : Rat := ((-100506094013 : Rat) / 2098517161539)
theorem q11EdgeEndpoint0082P02LogK_exact : logRed q11EdgeEndpoint0082P02LogArgument = q11EdgeEndpoint0082P02LogK := by
  have hBridge1 : q11EdgeEndpoint0082P02LogArgument = N3.frac (5678689) (1562500) := by simp only [q11EdgeEndpoint0082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-563791 : Int) * 5678689 + (2049020 : Int) * 1562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082P02LogArgument.num = (5678689 : Int) ∧ q11EdgeEndpoint0082P02LogArgument.den = (1562500 : Nat) := N3.canonical hInt2 (-563791) (2049020) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 22 ≤ 5678689 := by decide +kernel
  have hInt6 : (5678689 : Nat) < 2 ^ (22 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5678689 = 22 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 20 ≤ 1562500 := by decide +kernel
  have hInt9 : (1562500 : Nat) < 2 ^ (20 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1562500 = 20 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5678689 : Int) * 1 * (6250000 : Int) = (5678689 : Int) * 1562500 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P02LogArgument / pow2z (2 : Int)) = N3.frac (5678689) (6250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (5678689 : Int) * 3 ≤ (4 : Int) * 6250000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (6250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 6250000 ≤ (5678689 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (22 : Int) - 20 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5678689 : Int) - (Nat.log2 1562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082P02LogDown_exact : rdn (q11EdgeEndpoint0082P02LogArgument / pow2z q11EdgeEndpoint0082P02LogK) = q11EdgeEndpoint0082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeEndpoint0082P02LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P02LogArgument = N3.frac (5678689) (1562500) := by simp only [q11EdgeEndpoint0082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5678689 : Int) * 1 * (6250000 : Int) = (5678689 : Int) * 1562500 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02LogArgument / pow2z q11EdgeEndpoint0082P02LogK) = N3.frac (5678689) (6250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250000 : Nat) := by decide +kernel
  have hInt17 : (999005533763 : Int) * 6250000 ≤ (5678689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5678689 : Int) * 1099511627776 < ((999005533763 : Int)+1) * 6250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082P02LogArgument / pow2z q11EdgeEndpoint0082P02LogK)) = N3.frac (999005533763) 1099511627776 := root129_rdn_cert (999005533763 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P02LogDown = N3.frac (999005533763) (1099511627776) := by simp only [q11EdgeEndpoint0082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (999005533763 : Int) * 1099511627776 = (999005533763 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082P02LogArgument / pow2z q11EdgeEndpoint0082P02LogK)) = q11EdgeEndpoint0082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P02LogUp_exact : rup (q11EdgeEndpoint0082P02LogArgument / pow2z q11EdgeEndpoint0082P02LogK) = q11EdgeEndpoint0082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeEndpoint0082P02LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P02LogArgument = N3.frac (5678689) (1562500) := by simp only [q11EdgeEndpoint0082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5678689 : Int) * 1 * (6250000 : Int) = (5678689 : Int) * 1562500 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02LogArgument / pow2z q11EdgeEndpoint0082P02LogK) = N3.frac (5678689) (6250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250000 : Nat) := by decide +kernel
  have hInt17 : ((999005533764 : Int)-1) * 6250000 < (5678689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5678689 : Int) * 1099511627776 ≤ (999005533764 : Int) * 6250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082P02LogArgument / pow2z q11EdgeEndpoint0082P02LogK)) = N3.frac (999005533764) 1099511627776 := root129_rup_cert (999005533764 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P02LogUp = N3.frac (249751383441) (274877906944) := by simp only [q11EdgeEndpoint0082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (999005533764 : Int) * 274877906944 = (249751383441 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082P02LogArgument / pow2z q11EdgeEndpoint0082P02LogK)) = q11EdgeEndpoint0082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P02LogY_exact : logCoordinate q11EdgeEndpoint0082P02LogDown = q11EdgeEndpoint0082P02LogY := by
  have hBridge1 : q11EdgeEndpoint0082P02LogDown = N3.frac (999005533763) (1099511627776) := by simp only [q11EdgeEndpoint0082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((999005533763 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100506094013 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082P02LogDown - (1 : Rat)) = N3.frac (-100506094013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((999005533763 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098517161539 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082P02LogDown + (1 : Rat)) = N3.frac (2098517161539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-100506094013 : Int) * 1099511627776 * (2098517161539 : Int) = (-100506094013 : Int) * 1099511627776 * (2098517161539 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082P02LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P02LogDown + (1 : Rat))) = N3.frac (-100506094013) (2098517161539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082P02LogDown = ((q11EdgeEndpoint0082P02LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082P02LogDown = N3.frac (-100506094013) (2098517161539) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-100506094013 : Int) * 2098517161539 = (-100506094013 : Int) * 2098517161539 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082P02LogDown = q11EdgeEndpoint0082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082P02LogH0 : Rat := ((212714513122989690042358673545182334161445512602592674979164584211186618991875143797077070980770040636223889611328246111476644 : Rat) / 212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795)
def q11EdgeEndpoint0082P02LogH1 : Rat := ((16110785185596817820105609348077957765914152394844639542008829119977104813370948209253520687995993721 : Rat) / 48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395)
def q11EdgeEndpoint0082P02LogH2 : Rat := ((2195618474928489975588721453981194078825282876098183414114298404152640001824 : Rat) / 10960102757969979433274586909015149597875667264311029872654637406582080010995)
def q11EdgeEndpoint0082P02LogH3 : Rat := ((71235603871531329733800392880335503936017498405325 : Rat) / 497759515719556122917424259061987085618603782444319)
def q11EdgeEndpoint0082P02LogH4 : Rat := ((1797497419422757984419676 : Rat) / 16147172350003571876444577)
def q11EdgeEndpoint0082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P02LogP1 : Rat := ((10101474933749994444169 : Rat) / 4403774277273701420848521)
def q11EdgeEndpoint0082P02LogP2 : Rat := ((102039795837179454644887334697638367258100561 : Rat) / 19393227885177511282497049054363133205919627887441)
def q11EdgeEndpoint0082P02LogP3 : Rat := ((1030752439894235290479963473168473923020933913063445231809902078809 : Rat) / 85403398114051787791750027862455711152277926734891141864841330440899324761)
def q11EdgeEndpoint0082P02LogP4 : Rat := ((10412119934493265561221642140797781881550547902250049471225400844937144862263673588514721 : Rat) / 376097287806426606732279278557989738763980781931371296204183749426934601931821374608169196565528481)
def q11EdgeEndpoint0082P02LogP5 : Rat := ((105177768525482356226883836337627385636485494467476211201418726225634035652759093309590888819126836798669111849 : Rat) / 1656247561794345608065900606628996173547746031158153889553210538891262896734135863301602690681429926842825840139121812226601)
def q11EdgeEndpoint0082P02LogP6 : Rat := ((1062450592347919135203848415938415759590251688291989683934711022673270002457796655203639757169586738166025709844775797017139646858481 : Rat) / 7293740409427224463788547790591169410715895517855145606324185568188236431253378462730785854755188954988295612102653890266501641202558834705747707121)
theorem q11EdgeEndpoint0082P02LogH6_exact : hsum (q11EdgeEndpoint0082P02LogY ^ 2) 6 0 = q11EdgeEndpoint0082P02LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge8 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082P02LogH5_exact : hsum (q11EdgeEndpoint0082P02LogY ^ 2) 5 1 = q11EdgeEndpoint0082P02LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge8 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10101474933749994444169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4403774277273701420848521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH6)) = q11EdgeEndpoint0082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P02LogY ^ 2) 5 0 q11EdgeEndpoint0082P02LogH6 q11EdgeEndpoint0082P02LogH5 q11EdgeEndpoint0082P02LogH6_exact hBridge32
theorem q11EdgeEndpoint0082P02LogH4_exact : hsum (q11EdgeEndpoint0082P02LogY ^ 2) 4 2 = q11EdgeEndpoint0082P02LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge8 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P02LogH4 = N3.frac (1797497419422757984419676) (16147172350003571876444577) := by simp only [q11EdgeEndpoint0082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48441517050010715629333731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10101474933749994444169 : Int) * (1 : Int) * (48441517050010715629333731 : Int) = (10101474933749994444169 : Int) * 4403774277273701420848521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH5) = N3.frac (10101474933749994444169) (48441517050010715629333731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48441517050010715629333731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16147172350003571876444577 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48441517050010715629333731 + (10101474933749994444169 : Int) * 9) * (16147172350003571876444577 : Int) = (1797497419422757984419676 : Int) * 9 * 48441517050010715629333731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH5)) = N3.frac (1797497419422757984419676) (16147172350003571876444577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16147172350003571876444577 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16147172350003571876444577 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1797497419422757984419676 : Int) * 16147172350003571876444577 = (1797497419422757984419676 : Int) * 16147172350003571876444577 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH5)) = q11EdgeEndpoint0082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P02LogY ^ 2) 4 1 q11EdgeEndpoint0082P02LogH5 q11EdgeEndpoint0082P02LogH4 q11EdgeEndpoint0082P02LogH5_exact hBridge32
theorem q11EdgeEndpoint0082P02LogH3_exact : hsum (q11EdgeEndpoint0082P02LogY ^ 2) 3 3 = q11EdgeEndpoint0082P02LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge8 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P02LogH3 = N3.frac (71235603871531329733800392880335503936017498405325) (497759515719556122917424259061987085618603782444319) := by simp only [q11EdgeEndpoint0082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P02LogH4 = N3.frac (1797497419422757984419676) (16147172350003571876444577) := by simp only [q11EdgeEndpoint0082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16147172350003571876444577 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71108502245650874702489179865998155088371968920617 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10101474933749994444169 : Int) * (1797497419422757984419676 : Int) * (71108502245650874702489179865998155088371968920617 : Int) = (18157375125779290187316144905335549663647069244 : Int) * 4403774277273701420848521 * 16147172350003571876444577 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH4) = N3.frac (18157375125779290187316144905335549663647069244) (71108502245650874702489179865998155088371968920617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71108502245650874702489179865998155088371968920617 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (497759515719556122917424259061987085618603782444319 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71108502245650874702489179865998155088371968920617 + (18157375125779290187316144905335549663647069244 : Int) * 7) * (497759515719556122917424259061987085618603782444319 : Int) = (71235603871531329733800392880335503936017498405325 : Int) * 7 * 71108502245650874702489179865998155088371968920617 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH4)) = N3.frac (71235603871531329733800392880335503936017498405325) (497759515719556122917424259061987085618603782444319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (497759515719556122917424259061987085618603782444319 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (497759515719556122917424259061987085618603782444319 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71235603871531329733800392880335503936017498405325 : Int) * 497759515719556122917424259061987085618603782444319 = (71235603871531329733800392880335503936017498405325 : Int) * 497759515719556122917424259061987085618603782444319 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH4)) = q11EdgeEndpoint0082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P02LogY ^ 2) 3 2 q11EdgeEndpoint0082P02LogH4 q11EdgeEndpoint0082P02LogH3 q11EdgeEndpoint0082P02LogH4_exact hBridge32
theorem q11EdgeEndpoint0082P02LogH2_exact : hsum (q11EdgeEndpoint0082P02LogY ^ 2) 2 4 = q11EdgeEndpoint0082P02LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge8 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P02LogH2 = N3.frac (2195618474928489975588721453981194078825282876098183414114298404152640001824) (10960102757969979433274586909015149597875667264311029872654637406582080010995) := by simp only [q11EdgeEndpoint0082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P02LogH3 = N3.frac (71235603871531329733800392880335503936017498405325) (497759515719556122917424259061987085618603782444319) := by simp only [q11EdgeEndpoint0082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (497759515719556122917424259061987085618603782444319 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2192020551593995886654917381803029919575133452862205974530927481316416002199 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10101474933749994444169 : Int) * (71235603871531329733800392880335503936017498405325 : Int) * (2192020551593995886654917381803029919575133452862205974530927481316416002199 : Int) = (719584666898817786760814435632831850029884647195487916674184567244799925 : Int) * 4403774277273701420848521 * 497759515719556122917424259061987085618603782444319 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH3) = N3.frac (719584666898817786760814435632831850029884647195487916674184567244799925) (2192020551593995886654917381803029919575133452862205974530927481316416002199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2192020551593995886654917381803029919575133452862205974530927481316416002199 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10960102757969979433274586909015149597875667264311029872654637406582080010995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2192020551593995886654917381803029919575133452862205974530927481316416002199 + (719584666898817786760814435632831850029884647195487916674184567244799925 : Int) * 5) * (10960102757969979433274586909015149597875667264311029872654637406582080010995 : Int) = (2195618474928489975588721453981194078825282876098183414114298404152640001824 : Int) * 5 * 2192020551593995886654917381803029919575133452862205974530927481316416002199 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH3)) = N3.frac (2195618474928489975588721453981194078825282876098183414114298404152640001824) (10960102757969979433274586909015149597875667264311029872654637406582080010995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10960102757969979433274586909015149597875667264311029872654637406582080010995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10960102757969979433274586909015149597875667264311029872654637406582080010995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2195618474928489975588721453981194078825282876098183414114298404152640001824 : Int) * 10960102757969979433274586909015149597875667264311029872654637406582080010995 = (2195618474928489975588721453981194078825282876098183414114298404152640001824 : Int) * 10960102757969979433274586909015149597875667264311029872654637406582080010995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH3)) = q11EdgeEndpoint0082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P02LogY ^ 2) 2 3 q11EdgeEndpoint0082P02LogH3 q11EdgeEndpoint0082P02LogH2 q11EdgeEndpoint0082P02LogH3_exact hBridge32
theorem q11EdgeEndpoint0082P02LogH1_exact : hsum (q11EdgeEndpoint0082P02LogY ^ 2) 1 5 = q11EdgeEndpoint0082P02LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge8 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P02LogH1 = N3.frac (16110785185596817820105609348077957765914152394844639542008829119977104813370948209253520687995993721) (48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395) := by simp only [q11EdgeEndpoint0082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P02LogH2 = N3.frac (2195618474928489975588721453981194078825282876098183414114298404152640001824) (10960102757969979433274586909015149597875667264311029872654637406582080010995) := by simp only [q11EdgeEndpoint0082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10960102757969979433274586909015149597875667264311029872654637406582080010995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10101474933749994444169 : Int) * (2195618474928489975588721453981194078825282876098183414114298404152640001824 : Int) * (48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 : Int) = (22178984988568532113662431986174496566085612224867426607635394491569064065256073237393946026164256 : Int) * 4403774277273701420848521 * 10960102757969979433274586909015149597875667264311029872654637406582080010995 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH2) = N3.frac (22178984988568532113662431986174496566085612224867426607635394491569064065256073237393946026164256) (48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 + (22178984988568532113662431986174496566085612224867426607635394491569064065256073237393946026164256 : Int) * 3) * (48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 : Int) = (16110785185596817820105609348077957765914152394844639542008829119977104813370948209253520687995993721 : Int) * 3 * 48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH2)) = N3.frac (16110785185596817820105609348077957765914152394844639542008829119977104813370948209253520687995993721) (48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16110785185596817820105609348077957765914152394844639542008829119977104813370948209253520687995993721 : Int) * 48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 = (16110785185596817820105609348077957765914152394844639542008829119977104813370948209253520687995993721 : Int) * 48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH2)) = q11EdgeEndpoint0082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P02LogY ^ 2) 1 4 q11EdgeEndpoint0082P02LogH2 q11EdgeEndpoint0082P02LogH1 q11EdgeEndpoint0082P02LogH2_exact hBridge32
theorem q11EdgeEndpoint0082P02LogH0_exact : hsum (q11EdgeEndpoint0082P02LogY ^ 2) 0 6 = q11EdgeEndpoint0082P02LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge8 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P02LogH0 = N3.frac (212714513122989690042358673545182334161445512602592674979164584211186618991875143797077070980770040636223889611328246111476644) (212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795) := by simp only [q11EdgeEndpoint0082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P02LogH1 = N3.frac (16110785185596817820105609348077957765914152394844639542008829119977104813370948209253520687995993721) (48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395) := by simp only [q11EdgeEndpoint0082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10101474933749994444169 : Int) * (16110785185596817820105609348077957765914152394844639542008829119977104813370948209253520687995993721 : Int) * (212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 : Int) = (162742692715337007234762361127825222818105270629592486502565053474547244327708006704725676653200024727906793474280209062849 : Int) * 4403774277273701420848521 * 48265818601824747863975840748275349808044200347859316346203581176456607247917076408048380225909488395 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH1) = N3.frac (162742692715337007234762361127825222818105270629592486502565053474547244327708006704725676653200024727906793474280209062849) (212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 + (162742692715337007234762361127825222818105270629592486502565053474547244327708006704725676653200024727906793474280209062849 : Int) * 1) * (212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 : Int) = (212714513122989690042358673545182334161445512602592674979164584211186618991875143797077070980770040636223889611328246111476644 : Int) * 1 * 212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH1)) = N3.frac (212714513122989690042358673545182334161445512602592674979164584211186618991875143797077070980770040636223889611328246111476644) (212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (212714513122989690042358673545182334161445512602592674979164584211186618991875143797077070980770040636223889611328246111476644 : Int) * 212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 = (212714513122989690042358673545182334161445512602592674979164584211186618991875143797077070980770040636223889611328246111476644 : Int) * 212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P02LogY ^ 2) * q11EdgeEndpoint0082P02LogH1)) = q11EdgeEndpoint0082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P02LogY ^ 2) 0 5 q11EdgeEndpoint0082P02LogH1 q11EdgeEndpoint0082P02LogH0 q11EdgeEndpoint0082P02LogH1_exact hBridge32
theorem q11EdgeEndpoint0082P02LogP0_exact : (q11EdgeEndpoint0082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P02LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P02LogP1_exact : (q11EdgeEndpoint0082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P02LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogP1 = N3.frac (10101474933749994444169) (4403774277273701420848521) := by simp only [q11EdgeEndpoint0082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge10 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (10101474933749994444169 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 1 * 4403774277273701420848521 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02LogP0 * (q11EdgeEndpoint0082P02LogY ^ 2)) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10101474933749994444169 : Int) * 4403774277273701420848521 = (10101474933749994444169 : Int) * 4403774277273701420848521 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P02LogP0 * (q11EdgeEndpoint0082P02LogY ^ 2)) = q11EdgeEndpoint0082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P02LogY ^ 2) 0 q11EdgeEndpoint0082P02LogP0 q11EdgeEndpoint0082P02LogP1 q11EdgeEndpoint0082P02LogP0_exact hBridge19
theorem q11EdgeEndpoint0082P02LogP2_exact : (q11EdgeEndpoint0082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P02LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogP2 = N3.frac (102039795837179454644887334697638367258100561) (19393227885177511282497049054363133205919627887441) := by simp only [q11EdgeEndpoint0082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P02LogP1 = N3.frac (10101474933749994444169) (4403774277273701420848521) := by simp only [q11EdgeEndpoint0082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge10 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge9.trans hBridge8
  have hInt11 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19393227885177511282497049054363133205919627887441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10101474933749994444169 : Int) * (10101474933749994444169 : Int) * (19393227885177511282497049054363133205919627887441 : Int) = (102039795837179454644887334697638367258100561 : Int) * 4403774277273701420848521 * 4403774277273701420848521 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02LogP1 * (q11EdgeEndpoint0082P02LogY ^ 2)) = N3.frac (102039795837179454644887334697638367258100561) (19393227885177511282497049054363133205919627887441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19393227885177511282497049054363133205919627887441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19393227885177511282497049054363133205919627887441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (102039795837179454644887334697638367258100561 : Int) * 19393227885177511282497049054363133205919627887441 = (102039795837179454644887334697638367258100561 : Int) * 19393227885177511282497049054363133205919627887441 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P02LogP1 * (q11EdgeEndpoint0082P02LogY ^ 2)) = q11EdgeEndpoint0082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P02LogY ^ 2) 1 q11EdgeEndpoint0082P02LogP1 q11EdgeEndpoint0082P02LogP2 q11EdgeEndpoint0082P02LogP1_exact hBridge19
theorem q11EdgeEndpoint0082P02LogP3_exact : (q11EdgeEndpoint0082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P02LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogP3 = N3.frac (1030752439894235290479963473168473923020933913063445231809902078809) (85403398114051787791750027862455711152277926734891141864841330440899324761) := by simp only [q11EdgeEndpoint0082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P02LogP2 = N3.frac (102039795837179454644887334697638367258100561) (19393227885177511282497049054363133205919627887441) := by simp only [q11EdgeEndpoint0082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge10 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge9.trans hBridge8
  have hInt11 : (19393227885177511282497049054363133205919627887441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (85403398114051787791750027862455711152277926734891141864841330440899324761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (102039795837179454644887334697638367258100561 : Int) * (10101474933749994444169 : Int) * (85403398114051787791750027862455711152277926734891141864841330440899324761 : Int) = (1030752439894235290479963473168473923020933913063445231809902078809 : Int) * 19393227885177511282497049054363133205919627887441 * 4403774277273701420848521 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02LogP2 * (q11EdgeEndpoint0082P02LogY ^ 2)) = N3.frac (1030752439894235290479963473168473923020933913063445231809902078809) (85403398114051787791750027862455711152277926734891141864841330440899324761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85403398114051787791750027862455711152277926734891141864841330440899324761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (85403398114051787791750027862455711152277926734891141864841330440899324761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1030752439894235290479963473168473923020933913063445231809902078809 : Int) * 85403398114051787791750027862455711152277926734891141864841330440899324761 = (1030752439894235290479963473168473923020933913063445231809902078809 : Int) * 85403398114051787791750027862455711152277926734891141864841330440899324761 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P02LogP2 * (q11EdgeEndpoint0082P02LogY ^ 2)) = q11EdgeEndpoint0082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P02LogY ^ 2) 2 q11EdgeEndpoint0082P02LogP2 q11EdgeEndpoint0082P02LogP3 q11EdgeEndpoint0082P02LogP2_exact hBridge19
theorem q11EdgeEndpoint0082P02LogP4_exact : (q11EdgeEndpoint0082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P02LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogP4 = N3.frac (10412119934493265561221642140797781881550547902250049471225400844937144862263673588514721) (376097287806426606732279278557989738763980781931371296204183749426934601931821374608169196565528481) := by simp only [q11EdgeEndpoint0082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P02LogP3 = N3.frac (1030752439894235290479963473168473923020933913063445231809902078809) (85403398114051787791750027862455711152277926734891141864841330440899324761) := by simp only [q11EdgeEndpoint0082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge10 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge9.trans hBridge8
  have hInt11 : (85403398114051787791750027862455711152277926734891141864841330440899324761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (376097287806426606732279278557989738763980781931371296204183749426934601931821374608169196565528481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1030752439894235290479963473168473923020933913063445231809902078809 : Int) * (10101474933749994444169 : Int) * (376097287806426606732279278557989738763980781931371296204183749426934601931821374608169196565528481 : Int) = (10412119934493265561221642140797781881550547902250049471225400844937144862263673588514721 : Int) * 85403398114051787791750027862455711152277926734891141864841330440899324761 * 4403774277273701420848521 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02LogP3 * (q11EdgeEndpoint0082P02LogY ^ 2)) = N3.frac (10412119934493265561221642140797781881550547902250049471225400844937144862263673588514721) (376097287806426606732279278557989738763980781931371296204183749426934601931821374608169196565528481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (376097287806426606732279278557989738763980781931371296204183749426934601931821374608169196565528481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (376097287806426606732279278557989738763980781931371296204183749426934601931821374608169196565528481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10412119934493265561221642140797781881550547902250049471225400844937144862263673588514721 : Int) * 376097287806426606732279278557989738763980781931371296204183749426934601931821374608169196565528481 = (10412119934493265561221642140797781881550547902250049471225400844937144862263673588514721 : Int) * 376097287806426606732279278557989738763980781931371296204183749426934601931821374608169196565528481 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P02LogP3 * (q11EdgeEndpoint0082P02LogY ^ 2)) = q11EdgeEndpoint0082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P02LogY ^ 2) 3 q11EdgeEndpoint0082P02LogP3 q11EdgeEndpoint0082P02LogP4 q11EdgeEndpoint0082P02LogP3_exact hBridge19
theorem q11EdgeEndpoint0082P02LogP5_exact : (q11EdgeEndpoint0082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P02LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogP5 = N3.frac (105177768525482356226883836337627385636485494467476211201418726225634035652759093309590888819126836798669111849) (1656247561794345608065900606628996173547746031158153889553210538891262896734135863301602690681429926842825840139121812226601) := by simp only [q11EdgeEndpoint0082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P02LogP4 = N3.frac (10412119934493265561221642140797781881550547902250049471225400844937144862263673588514721) (376097287806426606732279278557989738763980781931371296204183749426934601931821374608169196565528481) := by simp only [q11EdgeEndpoint0082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge10 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge9.trans hBridge8
  have hInt11 : (376097287806426606732279278557989738763980781931371296204183749426934601931821374608169196565528481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1656247561794345608065900606628996173547746031158153889553210538891262896734135863301602690681429926842825840139121812226601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10412119934493265561221642140797781881550547902250049471225400844937144862263673588514721 : Int) * (10101474933749994444169 : Int) * (1656247561794345608065900606628996173547746031158153889553210538891262896734135863301602690681429926842825840139121812226601 : Int) = (105177768525482356226883836337627385636485494467476211201418726225634035652759093309590888819126836798669111849 : Int) * 376097287806426606732279278557989738763980781931371296204183749426934601931821374608169196565528481 * 4403774277273701420848521 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02LogP4 * (q11EdgeEndpoint0082P02LogY ^ 2)) = N3.frac (105177768525482356226883836337627385636485494467476211201418726225634035652759093309590888819126836798669111849) (1656247561794345608065900606628996173547746031158153889553210538891262896734135863301602690681429926842825840139121812226601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1656247561794345608065900606628996173547746031158153889553210538891262896734135863301602690681429926842825840139121812226601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1656247561794345608065900606628996173547746031158153889553210538891262896734135863301602690681429926842825840139121812226601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (105177768525482356226883836337627385636485494467476211201418726225634035652759093309590888819126836798669111849 : Int) * 1656247561794345608065900606628996173547746031158153889553210538891262896734135863301602690681429926842825840139121812226601 = (105177768525482356226883836337627385636485494467476211201418726225634035652759093309590888819126836798669111849 : Int) * 1656247561794345608065900606628996173547746031158153889553210538891262896734135863301602690681429926842825840139121812226601 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P02LogP4 * (q11EdgeEndpoint0082P02LogY ^ 2)) = q11EdgeEndpoint0082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P02LogY ^ 2) 4 q11EdgeEndpoint0082P02LogP4 q11EdgeEndpoint0082P02LogP5 q11EdgeEndpoint0082P02LogP4_exact hBridge19
theorem q11EdgeEndpoint0082P02LogP6_exact : (q11EdgeEndpoint0082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P02LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082P02LogP6 = N3.frac (1062450592347919135203848415938415759590251688291989683934711022673270002457796655203639757169586738166025709844775797017139646858481) (7293740409427224463788547790591169410715895517855145606324185568188236431253378462730785854755188954988295612102653890266501641202558834705747707121) := by simp only [q11EdgeEndpoint0082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P02LogP5 = N3.frac (105177768525482356226883836337627385636485494467476211201418726225634035652759093309590888819126836798669111849) (1656247561794345608065900606628996173547746031158153889553210538891262896734135863301602690681429926842825840139121812226601) := by simp only [q11EdgeEndpoint0082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge10 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge9.trans hBridge8
  have hInt11 : (1656247561794345608065900606628996173547746031158153889553210538891262896734135863301602690681429926842825840139121812226601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7293740409427224463788547790591169410715895517855145606324185568188236431253378462730785854755188954988295612102653890266501641202558834705747707121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105177768525482356226883836337627385636485494467476211201418726225634035652759093309590888819126836798669111849 : Int) * (10101474933749994444169 : Int) * (7293740409427224463788547790591169410715895517855145606324185568188236431253378462730785854755188954988295612102653890266501641202558834705747707121 : Int) = (1062450592347919135203848415938415759590251688291989683934711022673270002457796655203639757169586738166025709844775797017139646858481 : Int) * 1656247561794345608065900606628996173547746031158153889553210538891262896734135863301602690681429926842825840139121812226601 * 4403774277273701420848521 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02LogP5 * (q11EdgeEndpoint0082P02LogY ^ 2)) = N3.frac (1062450592347919135203848415938415759590251688291989683934711022673270002457796655203639757169586738166025709844775797017139646858481) (7293740409427224463788547790591169410715895517855145606324185568188236431253378462730785854755188954988295612102653890266501641202558834705747707121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7293740409427224463788547790591169410715895517855145606324185568188236431253378462730785854755188954988295612102653890266501641202558834705747707121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7293740409427224463788547790591169410715895517855145606324185568188236431253378462730785854755188954988295612102653890266501641202558834705747707121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1062450592347919135203848415938415759590251688291989683934711022673270002457796655203639757169586738166025709844775797017139646858481 : Int) * 7293740409427224463788547790591169410715895517855145606324185568188236431253378462730785854755188954988295612102653890266501641202558834705747707121 = (1062450592347919135203848415938415759590251688291989683934711022673270002457796655203639757169586738166025709844775797017139646858481 : Int) * 7293740409427224463788547790591169410715895517855145606324185568188236431253378462730785854755188954988295612102653890266501641202558834705747707121 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P02LogP5 * (q11EdgeEndpoint0082P02LogY ^ 2)) = q11EdgeEndpoint0082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P02LogY ^ 2) 5 q11EdgeEndpoint0082P02LogP5 q11EdgeEndpoint0082P02LogP6 q11EdgeEndpoint0082P02LogP5_exact hBridge19
def q11EdgeEndpoint0082P02LogPositive : QI := ⟨((709423205593 : Rat) / 549755813888), ((354711602797 : Rat) / 274877906944)⟩
theorem q11EdgeEndpoint0082P02LogPositive_exact : logPos q11EdgeEndpoint0082P02LogArgument q11EdgeEndpoint0082P02LogK = q11EdgeEndpoint0082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082P02LogArgument q11EdgeEndpoint0082P02LogK q11EdgeEndpoint0082P02LogDown q11EdgeEndpoint0082P02LogUp q11EdgeEndpoint0082P02LogY q11EdgeEndpoint0082P02LogH0 q11EdgeEndpoint0082P02LogP6 q11EdgeEndpoint0082P02LogPositive
    q11EdgeEndpoint0082P02LogDown_exact q11EdgeEndpoint0082P02LogUp_exact q11EdgeEndpoint0082P02LogY_exact q11EdgeEndpoint0082P02LogH0_exact q11EdgeEndpoint0082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P02LogDown = N3.frac (999005533763) (1099511627776) := by simp only [q11EdgeEndpoint0082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P02LogUp = N3.frac (249751383441) (274877906944) := by simp only [q11EdgeEndpoint0082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P02LogY = N3.frac (-100506094013) (2098517161539) := by simp only [q11EdgeEndpoint0082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P02LogH0 = N3.frac (212714513122989690042358673545182334161445512602592674979164584211186618991875143797077070980770040636223889611328246111476644) (212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795) := by simp only [q11EdgeEndpoint0082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082P02LogP6 = N3.frac (1062450592347919135203848415938415759590251688291989683934711022673270002457796655203639757169586738166025709844775797017139646858481) (7293740409427224463788547790591169410715895517855145606324185568188236431253378462730785854755188954988295612102653890266501641202558834705747707121) := by simp only [q11EdgeEndpoint0082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (999005533763 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098517161539 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-100506094013 : Int) * 1 < (0 : Int) * 2098517161539 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpoint0082P02LogY) = N3.frac (100506094013) (2098517161539) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100506094013) (2098517161539))
  have hInt18 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-100506094013 : Int) * (212714513122989690042358673545182334161445512602592674979164584211186618991875143797077070980770040636223889611328246111476644 : Int) * (446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505 : Int) = (-21379104853868724019027030795598071680457024209613155699001068516929577774685014485626921890599947819318148582592690733482473260117732372 : Int) * 2098517161539 * 212551770430274353035123911184054508938627407331963082492662019157712071747547435790372345304116840611495982817853965902413795 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogH0) = N3.frac (-21379104853868724019027030795598071680457024209613155699001068516929577774685014485626921890599947819318148582592690733482473260117732372) (446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-21379104853868724019027030795598071680457024209613155699001068516929577774685014485626921890599947819318148582592690733482473260117732372 : Int) * (446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505 : Int) = (-42758209707737448038054061591196143360914048419226311398002137033859155549370028971253843781199895638636297165185381466964946520235464744 : Int) * 1 * 446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogH0)) = N3.frac (-42758209707737448038054061591196143360914048419226311398002137033859155549370028971253843781199895638636297165185381466964946520235464744) (446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7293740409427224463788547790591169410715895517855145606324185568188236431253378462730785854755188954988295612102653890266501641202558834705747707121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15306039420993522798540564599806230602574204352077872651148977026000285850564070879713924030631711051553641742877109817290995004351878776350353160636218417619219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (100506094013 : Int) * (1062450592347919135203848415938415759590251688291989683934711022673270002457796655203639757169586738166025709844775797017139646858481 : Int) * (15306039420993522798540564599806230602574204352077872651148977026000285850564070879713924030631711051553641742877109817290995004351878776350353160636218417619219 : Int) = (106782759118687499007719646811707541951658642541806686568368221798787049449156051692733963093870975490472595196234095891911642319508111492374253 : Int) * 2098517161539 * 7293740409427224463788547790591169410715895517855145606324185568188236431253378462730785854755188954988295612102653890266501641202558834705747707121 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpoint0082P02LogY) * q11EdgeEndpoint0082P02LogP6) = N3.frac (106782759118687499007719646811707541951658642541806686568368221798787049449156051692733963093870975490472595196234095891911642319508111492374253) (15306039420993522798540564599806230602574204352077872651148977026000285850564070879713924030631711051553641742877109817290995004351878776350353160636218417619219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2098517161539 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-100506094013 : Int) * (-100506094013 : Int) * (4403774277273701420848521 : Int) = (10101474933749994444169 : Int) * 2098517161539 * 2098517161539 := by decide +kernel
  have hBridge37 : (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) = N3.frac (10101474933749994444169) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpoint0082P02LogY ^ 2) = (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogY) := pow_two q11EdgeEndpoint0082P02LogY
  have hBridge39 : (q11EdgeEndpoint0082P02LogY ^ 2) = N3.frac (10101474933749994444169) (4403774277273701420848521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4403774277273701420848521 - (10101474933749994444169 : Int) * 1) * (4403774277273701420848521 : Int) = (4393672802339951426404352 : Int) * 1 * 4403774277273701420848521 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpoint0082P02LogY ^ 2)) = N3.frac (4393672802339951426404352) (4403774277273701420848521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15306039420993522798540564599806230602574204352077872651148977026000285850564070879713924030631711051553641742877109817290995004351878776350353160636218417619219 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4403774277273701420848521 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (15270930088904441731646687036532539215583857285918915792402107836938551506387343169536192915087327557126220324499900882987938344734376759206697287032404629782528 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4393672802339951426404352 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (106782759118687499007719646811707541951658642541806686568368221798787049449156051692733963093870975490472595196234095891911642319508111492374253 : Int) * 4403774277273701420848521 * (15270930088904441731646687036532539215583857285918915792402107836938551506387343169536192915087327557126220324499900882987938344734376759206697287032404629782528 : Int) = (106782759118687499007719646811707541951658642541806686568368221798787049449156051692733963093870975490472595196234095891911642319508111492374253 : Int) * 15306039420993522798540564599806230602574204352077872651148977026000285850564070879713924030631711051553641742877109817290995004351878776350353160636218417619219 * (4393672802339951426404352 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpoint0082P02LogY) * q11EdgeEndpoint0082P02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P02LogY ^ 2))) = N3.frac (106782759118687499007719646811707541951658642541806686568368221798787049449156051692733963093870975490472595196234095891911642319508111492374253) (15270930088904441731646687036532539215583857285918915792402107836938551506387343169536192915087327557126220324499900882987938344734376759206697287032404629782528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (15270930088904441731646687036532539215583857285918915792402107836938551506387343169536192915087327557126220324499900882987938344734376759206697287032404629782528 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (7635465044452220865823343518266269607791928642959457896201053918469275753193671584768096457543663778563110162249950441493969172367188379603348643516202314891264 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (106782759118687499007719646811707541951658642541806686568368221798787049449156051692733963093870975490472595196234095891911642319508111492374253 : Int) * (7635465044452220865823343518266269607791928642959457896201053918469275753193671584768096457543663778563110162249950441493969172367188379603348643516202314891264 : Int) = (106782759118687499007719646811707541951658642541806686568368221798787049449156051692733963093870975490472595196234095891911642319508111492374253 : Int) * 1 * 15270930088904441731646687036532539215583857285918915792402107836938551506387343169536192915087327557126220324499900882987938344734376759206697287032404629782528 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpoint0082P02LogY) * q11EdgeEndpoint0082P02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P02LogY ^ 2)))) = N3.frac (106782759118687499007719646811707541951658642541806686568368221798787049449156051692733963093870975490472595196234095891911642319508111492374253) (7635465044452220865823343518266269607791928642959457896201053918469275753193671584768096457543663778563110162249950441493969172367188379603348643516202314891264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeEndpoint0082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeEndpoint0082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeEndpoint0082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpoint0082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((249751383441 : Int) * 1099511627776 - (999005533763 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeEndpoint0082P02LogUp - q11EdgeEndpoint0082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (999005533763 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (999005533763 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (999005533763 : Int) = (1 : Int) * 1099511627776 * (999005533763 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P02LogUp - q11EdgeEndpoint0082P02LogDown) / q11EdgeEndpoint0082P02LogDown) = N3.frac (1) (999005533763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7635465044452220865823343518266269607791928642959457896201053918469275753193671584768096457543663778563110162249950441493969172367188379603348643516202314891264 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-42758209707737448038054061591196143360914048419226311398002137033859155549370028971253843781199895638636297165185381466964946520235464744 : Int) * 7635465044452220865823343518266269607791928642959457896201053918469275753193671584768096457543663778563110162249950441493969172367188379603348643516202314891264 - (106782759118687499007719646811707541951658642541806686568368221798787049449156051692733963093870975490472595196234095891911642319508111492374253 : Int) * 446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505) * (2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640 : Int) = (-281798374604451204284854482281814774208428699946952018372586280055213032328866274809557875836909023025624726108354626767954859093220191751043323268891587940336237 : Int) * 446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505 * 7635465044452220865823343518266269607791928642959457896201053918469275753193671584768096457543663778563110162249950441493969172367188379603348643516202314891264 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P02LogY) * q11EdgeEndpoint0082P02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P02LogY ^ 2))))) = N3.frac (-281798374604451204284854482281814774208428699946952018372586280055213032328866274809557875836909023025624726108354626767954859093220191751043323268891587940336237) (2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpoint0082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (280347255908403876623343205884219531917561772111834649089565826283518902299839359296390260329657607531242123839018909451978505264412644018868372702955044864000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-281798374604451204284854482281814774208428699946952018372586280055213032328866274809557875836909023025624726108354626767954859093220191751043323268891587940336237 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640) * (280347255908403876623343205884219531917561772111834649089565826283518902299839359296390260329657607531242123839018909451978505264412644018868372702955044864000000000000000000000 : Int) = (361769432794725996424273393945496163520913457996624444752213936924928832389392085923495365990904638799911578839128854606407472181981096371055782717940342778698923770052144540451 : Int) * 2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P02LogY) * q11EdgeEndpoint0082P02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P02LogY ^ 2))))) + ((q11EdgeEndpoint0082P02LogK : Rat) * L2.lo)) = N3.frac (361769432794725996424273393945496163520913457996624444752213936924928832389392085923495365990904638799911578839128854606407472181981096371055782717940342778698923770052144540451) (280347255908403876623343205884219531917561772111834649089565826283518902299839359296390260329657607531242123839018909451978505264412644018868372702955044864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7635465044452220865823343518266269607791928642959457896201053918469275753193671584768096457543663778563110162249950441493969172367188379603348643516202314891264 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-42758209707737448038054061591196143360914048419226311398002137033859155549370028971253843781199895638636297165185381466964946520235464744 : Int) * 7635465044452220865823343518266269607791928642959457896201053918469275753193671584768096457543663778563110162249950441493969172367188379603348643516202314891264 + (106782759118687499007719646811707541951658642541806686568368221798787049449156051692733963093870975490472595196234095891911642319508111492374253 : Int) * 446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505) * (2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640 : Int) = (-281798374604451122062129960892440538264300654932144715595431522864064374685335489743529799986749219620473143827703499104056557992966354979078737247645738812161427 : Int) * 446043537963428488044297839667110004695342890388981924981238005238914376385098360339570033091517648091245030915424019376947487752037030505 * 7635465044452220865823343518266269607791928642959457896201053918469275753193671584768096457543663778563110162249950441493969172367188379603348643516202314891264 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P02LogY) * q11EdgeEndpoint0082P02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P02LogY ^ 2))))) = N3.frac (-281798374604451122062129960892440538264300654932144715595431522864064374685335489743529799986749219620473143827703499104056557992966354979078737247645738812161427) (2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (999005533763 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-281798374604451122062129960892440538264300654932144715595431522864064374685335489743529799986749219620473143827703499104056557992966354979078737247645738812161427 : Int) * 999005533763 + (1 : Int) * 2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640) * (2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640 : Int) = (-281798374601508541723219149039356399429376588632751326809163173291154997180936005972980195389908244137342715298717283324158822151383978393548840896823447308320147 : Int) * 2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640 * 999005533763 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P02LogY) * q11EdgeEndpoint0082P02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P02LogY ^ 2))))) + ((q11EdgeEndpoint0082P02LogUp - q11EdgeEndpoint0082P02LogDown) / q11EdgeEndpoint0082P02LogDown)) = N3.frac (-281798374601508541723219149039356399429376588632751326809163173291154997180936005972980195389908244137342715298717283324158822151383978393548840896823447308320147) (2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpoint0082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (280347255908403876623343205884219531917561772111834649089565826283518902299839359296390260329657607531242123839018909451978505264412644018868372702955044864000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-281798374601508541723219149039356399429376588632751326809163173291154997180936005972980195389908244137342715298717283324158822151383978393548840896823447308320147 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640) * (280347255908403876623343205884219531917561772111834649089565826283518902299839359296390260329657607531242123839018909451978505264412644018868372702955044864000000000000000000000 : Int) = (361769432795006630595522272551022761959723433222384496399535913760097367405261711048789004485106289992438724709523176482293400504464986446495697291112995565364903961808152286429 : Int) * 2939654042114105033341987254532513798999892527539391290037405758610671164979563560135717136154310554746797412466230919975178131361367526147289227753737891233136640 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P02LogY) * q11EdgeEndpoint0082P02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P02LogY ^ 2))))) + ((q11EdgeEndpoint0082P02LogUp - q11EdgeEndpoint0082P02LogDown) / q11EdgeEndpoint0082P02LogDown)) + ((q11EdgeEndpoint0082P02LogK : Rat) * L2.hi)) = N3.frac (361769432795006630595522272551022761959723433222384496399535913760097367405261711048789004485106289992438724709523176482293400504464986446495697291112995565364903961808152286429) (280347255908403876623343205884219531917561772111834649089565826283518902299839359296390260329657607531242123839018909451978505264412644018868372702955044864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (280347255908403876623343205884219531917561772111834649089565826283518902299839359296390260329657607531242123839018909451978505264412644018868372702955044864000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1418846411186 : Int) * 280347255908403876623343205884219531917561772111834649089565826283518902299839359296390260329657607531242123839018909451978505264412644018868372702955044864000000000000000000000 ≤ (361769432794725996424273393945496163520913457996624444752213936924928832389392085923495365990904638799911578839128854606407472181981096371055782717940342778698923770052144540451 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (361769432794725996424273393945496163520913457996624444752213936924928832389392085923495365990904638799911578839128854606407472181981096371055782717940342778698923770052144540451 : Int) * 1099511627776 < ((1418846411186 : Int)+1) * 280347255908403876623343205884219531917561772111834649089565826283518902299839359296390260329657607531242123839018909451978505264412644018868372702955044864000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P02LogY) * q11EdgeEndpoint0082P02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P02LogY ^ 2))))) + ((q11EdgeEndpoint0082P02LogK : Rat) * L2.lo))) = N3.frac (1418846411186) 1099511627776 := root129_rdn_cert (1418846411186 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (280347255908403876623343205884219531917561772111834649089565826283518902299839359296390260329657607531242123839018909451978505264412644018868372702955044864000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1418846411188 : Int)-1) * 280347255908403876623343205884219531917561772111834649089565826283518902299839359296390260329657607531242123839018909451978505264412644018868372702955044864000000000000000000000 < (361769432795006630595522272551022761959723433222384496399535913760097367405261711048789004485106289992438724709523176482293400504464986446495697291112995565364903961808152286429 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (361769432795006630595522272551022761959723433222384496399535913760097367405261711048789004485106289992438724709523176482293400504464986446495697291112995565364903961808152286429 : Int) * 1099511627776 ≤ (1418846411188 : Int) * 280347255908403876623343205884219531917561772111834649089565826283518902299839359296390260329657607531242123839018909451978505264412644018868372702955044864000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P02LogY) * q11EdgeEndpoint0082P02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P02LogY ^ 2))))) + ((q11EdgeEndpoint0082P02LogUp - q11EdgeEndpoint0082P02LogDown) / q11EdgeEndpoint0082P02LogDown)) + ((q11EdgeEndpoint0082P02LogK : Rat) * L2.hi))) = N3.frac (1418846411188) 1099511627776 := root129_rup_cert (1418846411188 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpoint0082P02LogPositive.lo = N3.frac (709423205593) (549755813888) := by simp only [q11EdgeEndpoint0082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpoint0082P02LogPositive.hi = N3.frac (354711602797) (274877906944) := by simp only [q11EdgeEndpoint0082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1418846411186 : Int) * 549755813888 = (709423205593 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P02LogY) * q11EdgeEndpoint0082P02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P02LogY ^ 2))))) + ((q11EdgeEndpoint0082P02LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1418846411188 : Int) * 274877906944 = (354711602797 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P02LogY * q11EdgeEndpoint0082P02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P02LogY) * q11EdgeEndpoint0082P02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P02LogY ^ 2))))) + ((q11EdgeEndpoint0082P02LogUp - q11EdgeEndpoint0082P02LogDown) / q11EdgeEndpoint0082P02LogDown)) + ((q11EdgeEndpoint0082P02LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpoint0082P02LogValue : QI := ⟨((709423205593 : Rat) / 549755813888), ((354711602797 : Rat) / 274877906944)⟩
theorem q11EdgeEndpoint0082P02LogValue_exact : logI q11EdgeEndpoint0082P02LogArgument = q11EdgeEndpoint0082P02LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082P02LogArgument q11EdgeEndpoint0082P02LogK q11EdgeEndpoint0082P02LogPositive q11EdgeEndpoint0082P02LogValue q11EdgeEndpoint0082P02LogK_exact q11EdgeEndpoint0082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P02LogArgument = N3.frac (5678689) (1562500) := by simp only [q11EdgeEndpoint0082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1562500 < (5678689 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P02LogPositive.lo = N3.frac (709423205593) (549755813888) := by simp only [q11EdgeEndpoint0082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P02LogPositive.hi = N3.frac (354711602797) (274877906944) := by simp only [q11EdgeEndpoint0082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P02LogValue.lo = N3.frac (709423205593) (549755813888) := by simp only [q11EdgeEndpoint0082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P02LogValue.hi = N3.frac (354711602797) (274877906944) := by simp only [q11EdgeEndpoint0082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (709423205593 : Int) * 549755813888 = (709423205593 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P02LogPositive.lo = q11EdgeEndpoint0082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (354711602797 : Int) * 274877906944 = (354711602797 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P02LogPositive.hi = q11EdgeEndpoint0082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082P02AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082P02AtanArgument = q11EdgeEndpoint0082P02AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P02AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P02AtanArgument = q11EdgeEndpoint0082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P02AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082P02AtanMagnitude = q11EdgeEndpoint0082P02AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P02AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P02AtanMagnitude = q11EdgeEndpoint0082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P02AtanIndex_exact : atIdx q11EdgeEndpoint0082P02AtanReduced = q11EdgeEndpoint0082P02AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082P02AtanIndex]
theorem q11EdgeEndpoint0082P02AtanRatio_exact : (q11EdgeEndpoint0082P02AtanReduced - (q11EdgeEndpoint0082P02AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082P02AtanReduced * ((q11EdgeEndpoint0082P02AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082P02AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P02AtanReduced - ((q11EdgeEndpoint0082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P02AtanReduced * ((q11EdgeEndpoint0082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082P02AtanReduced * ((q11EdgeEndpoint0082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P02AtanReduced - ((q11EdgeEndpoint0082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P02AtanReduced * ((q11EdgeEndpoint0082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082P02AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P02AtanReduced - ((q11EdgeEndpoint0082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P02AtanReduced * ((q11EdgeEndpoint0082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082P02AtanDown_exact : rdn q11EdgeEndpoint0082P02AtanRatio = q11EdgeEndpoint0082P02AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082P02AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082P02AtanRatio) = q11EdgeEndpoint0082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082P02AtanUp_exact : rup q11EdgeEndpoint0082P02AtanRatio = q11EdgeEndpoint0082P02AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082P02AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P02AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082P02AtanRatio) = q11EdgeEndpoint0082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082P02AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082P02AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082P02AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082P02AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P02AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P02AtanH6_exact : hsum (-q11EdgeEndpoint0082P02AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082P02AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082P02AtanH5_exact : hsum (-q11EdgeEndpoint0082P02AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082P02AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH6)) = q11EdgeEndpoint0082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P02AtanDown ^ 2) 5 0 q11EdgeEndpoint0082P02AtanH6 q11EdgeEndpoint0082P02AtanH5 q11EdgeEndpoint0082P02AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082P02AtanH4_exact : hsum (-q11EdgeEndpoint0082P02AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082P02AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P02AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH5)) = q11EdgeEndpoint0082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P02AtanDown ^ 2) 4 1 q11EdgeEndpoint0082P02AtanH5 q11EdgeEndpoint0082P02AtanH4 q11EdgeEndpoint0082P02AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082P02AtanH3_exact : hsum (-q11EdgeEndpoint0082P02AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082P02AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P02AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P02AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH4)) = q11EdgeEndpoint0082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P02AtanDown ^ 2) 3 2 q11EdgeEndpoint0082P02AtanH4 q11EdgeEndpoint0082P02AtanH3 q11EdgeEndpoint0082P02AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082P02AtanH2_exact : hsum (-q11EdgeEndpoint0082P02AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082P02AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P02AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P02AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH3)) = q11EdgeEndpoint0082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P02AtanDown ^ 2) 2 3 q11EdgeEndpoint0082P02AtanH3 q11EdgeEndpoint0082P02AtanH2 q11EdgeEndpoint0082P02AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082P02AtanH1_exact : hsum (-q11EdgeEndpoint0082P02AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082P02AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P02AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P02AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH2)) = q11EdgeEndpoint0082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P02AtanDown ^ 2) 1 4 q11EdgeEndpoint0082P02AtanH2 q11EdgeEndpoint0082P02AtanH1 q11EdgeEndpoint0082P02AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082P02AtanH0_exact : hsum (-q11EdgeEndpoint0082P02AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082P02AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P02AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P02AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P02AtanDown ^ 2)) * q11EdgeEndpoint0082P02AtanH1)) = q11EdgeEndpoint0082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P02AtanDown ^ 2) 0 5 q11EdgeEndpoint0082P02AtanH1 q11EdgeEndpoint0082P02AtanH0 q11EdgeEndpoint0082P02AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082P02AtanP0_exact : (q11EdgeEndpoint0082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P02AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P02AtanP1_exact : (q11EdgeEndpoint0082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P02AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02AtanP0 * (q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P02AtanP0 * (q11EdgeEndpoint0082P02AtanDown ^ 2)) = q11EdgeEndpoint0082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P02AtanDown ^ 2) 0 q11EdgeEndpoint0082P02AtanP0 q11EdgeEndpoint0082P02AtanP1 q11EdgeEndpoint0082P02AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082P02AtanP2_exact : (q11EdgeEndpoint0082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P02AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P02AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02AtanP1 * (q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P02AtanP1 * (q11EdgeEndpoint0082P02AtanDown ^ 2)) = q11EdgeEndpoint0082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P02AtanDown ^ 2) 1 q11EdgeEndpoint0082P02AtanP1 q11EdgeEndpoint0082P02AtanP2 q11EdgeEndpoint0082P02AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082P02AtanP3_exact : (q11EdgeEndpoint0082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P02AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P02AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02AtanP2 * (q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P02AtanP2 * (q11EdgeEndpoint0082P02AtanDown ^ 2)) = q11EdgeEndpoint0082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P02AtanDown ^ 2) 2 q11EdgeEndpoint0082P02AtanP2 q11EdgeEndpoint0082P02AtanP3 q11EdgeEndpoint0082P02AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082P02AtanP4_exact : (q11EdgeEndpoint0082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P02AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P02AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02AtanP3 * (q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P02AtanP3 * (q11EdgeEndpoint0082P02AtanDown ^ 2)) = q11EdgeEndpoint0082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P02AtanDown ^ 2) 3 q11EdgeEndpoint0082P02AtanP3 q11EdgeEndpoint0082P02AtanP4 q11EdgeEndpoint0082P02AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082P02AtanP5_exact : (q11EdgeEndpoint0082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P02AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P02AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02AtanP4 * (q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P02AtanP4 * (q11EdgeEndpoint0082P02AtanDown ^ 2)) = q11EdgeEndpoint0082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P02AtanDown ^ 2) 4 q11EdgeEndpoint0082P02AtanP4 q11EdgeEndpoint0082P02AtanP5 q11EdgeEndpoint0082P02AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082P02AtanP6_exact : (q11EdgeEndpoint0082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P02AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082P02AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P02AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanDown) := pow_two q11EdgeEndpoint0082P02AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P02AtanP5 * (q11EdgeEndpoint0082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P02AtanP5 * (q11EdgeEndpoint0082P02AtanDown ^ 2)) = q11EdgeEndpoint0082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P02AtanDown ^ 2) 5 q11EdgeEndpoint0082P02AtanP5 q11EdgeEndpoint0082P02AtanP6 q11EdgeEndpoint0082P02AtanP5_exact hBridge19
def q11EdgeEndpoint0082P02AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P02AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P02AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P02AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082P02AtanSeries_exact : atser q11EdgeEndpoint0082P02AtanRatio = q11EdgeEndpoint0082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082P02AtanRatio q11EdgeEndpoint0082P02AtanDown q11EdgeEndpoint0082P02AtanUp q11EdgeEndpoint0082P02AtanH0 q11EdgeEndpoint0082P02AtanP6 q11EdgeEndpoint0082P02AtanSeries
    q11EdgeEndpoint0082P02AtanDown_exact q11EdgeEndpoint0082P02AtanUp_exact q11EdgeEndpoint0082P02AtanH0_exact q11EdgeEndpoint0082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P02AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P02AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P02AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanH0) - ((q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanH0) + ((q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082P02AtanUp - q11EdgeEndpoint0082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanH0) + ((q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P02AtanUp - q11EdgeEndpoint0082P02AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082P02AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082P02AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanH0) - ((q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanH0) + ((q11EdgeEndpoint0082P02AtanDown * q11EdgeEndpoint0082P02AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P02AtanUp - q11EdgeEndpoint0082P02AtanDown)) = q11EdgeEndpoint0082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082P02AtanShifted_exact : atanS q11EdgeEndpoint0082P02AtanReduced = q11EdgeEndpoint0082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082P02AtanReduced q11EdgeEndpoint0082P02AtanRatio q11EdgeEndpoint0082P02AtanIndex q11EdgeEndpoint0082P02AtanSeries q11EdgeEndpoint0082P02AtanShifted
    q11EdgeEndpoint0082P02AtanIndex_exact q11EdgeEndpoint0082P02AtanRatio_exact q11EdgeEndpoint0082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P02AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P02AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082P02AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082P02AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082P02AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082P02AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082P02AtanSeries.lo) = q11EdgeEndpoint0082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082P02AtanSeries.hi) = q11EdgeEndpoint0082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082P02AtanPositive_exact : atanP q11EdgeEndpoint0082P02AtanMagnitude = q11EdgeEndpoint0082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082P02AtanMagnitude q11EdgeEndpoint0082P02AtanReduced q11EdgeEndpoint0082P02AtanShifted q11EdgeEndpoint0082P02AtanPositive
    q11EdgeEndpoint0082P02AtanReduced_exact q11EdgeEndpoint0082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P02AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P02AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P02AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P02AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P02AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P02AtanShifted.lo = q11EdgeEndpoint0082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P02AtanShifted.hi = q11EdgeEndpoint0082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082P02AtanValue_exact : atanI q11EdgeEndpoint0082P02AtanArgument = q11EdgeEndpoint0082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082P02AtanArgument q11EdgeEndpoint0082P02AtanMagnitude q11EdgeEndpoint0082P02AtanPositive q11EdgeEndpoint0082P02AtanValue
    q11EdgeEndpoint0082P02AtanMagnitude_exact q11EdgeEndpoint0082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P02AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P02AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P02AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082P02AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082P02AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082P02AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082P02AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082P02AtanPositive.lo) = q11EdgeEndpoint0082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082P02AtanPositive.hi) = q11EdgeEndpoint0082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082P02 : EV := ⟨⟨((-371832284025 : Rat) / 549755813888), ((-743664568047 : Rat) / 1099511627776)⟩, ⟨((709423205593 : Rat) / 1099511627776), ((354711602797 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082P02AtU_exact : edge q11EdgeEndpoint0082P02U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P02 := by
  refine q11Edge082_exact q11EdgeEndpoint0082P02U q11EdgeEndpoint0082Y q11EdgeEndpoint0082P02LogArgument q11EdgeEndpoint0082P02AtanArgument q11EdgeEndpoint0082P02LogValue q11EdgeEndpoint0082P02AtanValue q11EdgeEndpoint0082P02
    q11EdgeEndpoint0082P02LogArgument_exact q11EdgeEndpoint0082P02AtanArgument_exact q11EdgeEndpoint0082P02LogValue_exact q11EdgeEndpoint0082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P02U = N3.frac (2383) (1250) := by simp only [q11EdgeEndpoint0082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (1250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1250 ≤ (2383 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082P02LogValue.lo = N3.frac (709423205593) (549755813888) := by simp only [q11EdgeEndpoint0082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082P02LogValue.hi = N3.frac (354711602797) (274877906944) := by simp only [q11EdgeEndpoint0082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (709423205593 : Int) * (1099511627776 : Int) = (709423205593 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.lo) = N3.frac (709423205593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (354711602797 : Int) * (549755813888 : Int) = (354711602797 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.hi) = N3.frac (354711602797) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082P02AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082P02AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((709423205593 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390088422183 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.lo) - (1 : Rat)) = N3.frac (-390088422183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2383 : Int) * (-390088422183 : Int) * (1374389534720000 : Int) = (-929580710062089 : Int) * 1250 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.lo) - (1 : Rat))) = N3.frac (-929580710062089) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P02AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-929580710062089 : Int) * 1 + (0 : Int) * 1374389534720000) * (1374389534720000 : Int) = (-929580710062089 : Int) * 1374389534720000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P02AtanValue.lo)) = N3.frac (-929580710062089) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((354711602797 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195044211091 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.hi) - (1 : Rat)) = N3.frac (-195044211091) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2383 : Int) * (-195044211091 : Int) * (687194767360000 : Int) = (-464790355029853 : Int) * 1250 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.hi) - (1 : Rat))) = N3.frac (-464790355029853) (687194767360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P02AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-464790355029853 : Int) * 1 + (0 : Int) * 687194767360000) * (687194767360000 : Int) = (-464790355029853 : Int) * 687194767360000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P02AtanValue.hi)) = N3.frac (-464790355029853) (687194767360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374389534720000 : Nat) := by decide +kernel
  have hInt79 : (-743664568050 : Int) * 1374389534720000 ≤ (-929580710062089 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-929580710062089 : Int) * 1099511627776 < ((-743664568050 : Int)+1) * 1374389534720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P02AtanValue.lo))) = N3.frac (-743664568050) 1099511627776 := root129_rdn_cert (-743664568050 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687194767360000 : Nat) := by decide +kernel
  have hInt83 : ((-743664568047 : Int)-1) * 687194767360000 < (-464790355029853 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-464790355029853 : Int) * 1099511627776 ≤ (-743664568047 : Int) * 687194767360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P02AtanValue.hi))) = N3.frac (-743664568047) 1099511627776 := root129_rup_cert (-743664568047 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082P02.g.lo = N3.frac (-371832284025) (549755813888) := by simp only [q11EdgeEndpoint0082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-743664568050 : Int) * 549755813888 = (-371832284025 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P02AtanValue.lo))) = q11EdgeEndpoint0082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082P02.g.hi = N3.frac (-743664568047) (1099511627776) := by simp only [q11EdgeEndpoint0082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-743664568047 : Int) * 1099511627776 = (-743664568047 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P02AtanValue.hi))) = q11EdgeEndpoint0082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082P02.l.lo = N3.frac (709423205593) (1099511627776) := by simp only [q11EdgeEndpoint0082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (709423205593 : Int) * 1099511627776 = (709423205593 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.lo) = q11EdgeEndpoint0082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082P02.l.hi = N3.frac (354711602797) (549755813888) := by simp only [q11EdgeEndpoint0082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (354711602797 : Int) * 549755813888 = (354711602797 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P02LogValue.hi) = q11EdgeEndpoint0082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082P02.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082P02AtanValue.lo = q11EdgeEndpoint0082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082P02.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082P02AtanValue.hi = q11EdgeEndpoint0082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082P02_exact : edge (q11EdgeEndpoint0082X - pinnedEdge 2) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P02 := by
  rw [q11EdgeEndpoint0082P02U_exact]
  exact q11EdgeEndpoint0082P02AtU_exact

end Li2Lean.P0.Q11Data
end
