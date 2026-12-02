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

def q11EdgeEndpoint0082P06U : Rat := ((879 : Rat) / 625)
def q11EdgeEndpoint0082P06LogArgument : Rat := ((772641 : Rat) / 390625)
def q11EdgeEndpoint0082P06AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P06U_exact : q11EdgeEndpoint0082X - pinnedEdge 6 = q11EdgeEndpoint0082P06U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 32 - (32 : Int) * 625) * (625 : Int) = (879 : Int) * 625 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X - pinnedEdge 6) = N3.frac (879) (625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082P06U = N3.frac (879) (625) := by simp only [q11EdgeEndpoint0082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (879 : Int) * 625 = (879 : Int) * 625 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X - pinnedEdge 6) = q11EdgeEndpoint0082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082P06LogArgument_exact : q11EdgeEndpoint0082P06U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082P06LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082P06U = N3.frac (879) (625) := by simp only [q11EdgeEndpoint0082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (879 : Int) * (879 : Int) * (390625 : Int) = (772641 : Int) * 625 * 625 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06U * q11EdgeEndpoint0082P06U) = N3.frac (772641) (390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06U ^ 2) = (q11EdgeEndpoint0082P06U * q11EdgeEndpoint0082P06U) := pow_two q11EdgeEndpoint0082P06U
  have hBridge8 : (q11EdgeEndpoint0082P06U ^ 2) = N3.frac (772641) (390625) := hBridge7.trans hBridge6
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
  have hInt20 : ((772641 : Int) * 1 + (0 : Int) * 390625) * (390625 : Int) = (772641 : Int) * 390625 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082P06U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (772641) (390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082P06LogArgument = N3.frac (772641) (390625) := by simp only [q11EdgeEndpoint0082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (772641 : Int) * 390625 = (772641 : Int) * 390625 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082P06U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082P06AtanArgument_exact : q11EdgeEndpoint0082P06U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P06AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082P06U = N3.frac (879) (625) := by simp only [q11EdgeEndpoint0082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082P06U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082P06U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082P06AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082P06U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082P06AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082P06LogK : Int := 1
def q11EdgeEndpoint0082P06LogDown : Rat := ((1087395537403 : Rat) / 1099511627776)
def q11EdgeEndpoint0082P06LogUp : Rat := ((271848884351 : Rat) / 274877906944)
def q11EdgeEndpoint0082P06LogY : Rat := ((-12116090373 : Rat) / 2186907165179)
theorem q11EdgeEndpoint0082P06LogK_exact : logRed q11EdgeEndpoint0082P06LogArgument = q11EdgeEndpoint0082P06LogK := by
  have hBridge1 : q11EdgeEndpoint0082P06LogArgument = N3.frac (772641) (390625) := by simp only [q11EdgeEndpoint0082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-93289 : Int) * 772641 + (184522 : Int) * 390625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082P06LogArgument.num = (772641 : Int) ∧ q11EdgeEndpoint0082P06LogArgument.den = (390625 : Nat) := N3.canonical hInt2 (-93289) (184522) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 19 ≤ 772641 := by decide +kernel
  have hInt6 : (772641 : Nat) < 2 ^ (19 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 772641 = 19 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 18 ≤ 390625 := by decide +kernel
  have hInt9 : (390625 : Nat) < 2 ^ (18 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 390625 = 18 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (772641 : Int) * 1 * (781250 : Int) = (772641 : Int) * 390625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P06LogArgument / pow2z (1 : Int)) = N3.frac (772641) (781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (772641 : Int) * 3 ≤ (4 : Int) * 781250 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (781250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 781250 ≤ (772641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (19 : Int) - 18 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 772641 : Int) - (Nat.log2 390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082P06LogDown_exact : rdn (q11EdgeEndpoint0082P06LogArgument / pow2z q11EdgeEndpoint0082P06LogK) = q11EdgeEndpoint0082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpoint0082P06LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P06LogArgument = N3.frac (772641) (390625) := by simp only [q11EdgeEndpoint0082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (772641 : Int) * 1 * (781250 : Int) = (772641 : Int) * 390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06LogArgument / pow2z q11EdgeEndpoint0082P06LogK) = N3.frac (772641) (781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781250 : Nat) := by decide +kernel
  have hInt17 : (1087395537403 : Int) * 781250 ≤ (772641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (772641 : Int) * 1099511627776 < ((1087395537403 : Int)+1) * 781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082P06LogArgument / pow2z q11EdgeEndpoint0082P06LogK)) = N3.frac (1087395537403) 1099511627776 := root129_rdn_cert (1087395537403 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P06LogDown = N3.frac (1087395537403) (1099511627776) := by simp only [q11EdgeEndpoint0082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1087395537403 : Int) * 1099511627776 = (1087395537403 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082P06LogArgument / pow2z q11EdgeEndpoint0082P06LogK)) = q11EdgeEndpoint0082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P06LogUp_exact : rup (q11EdgeEndpoint0082P06LogArgument / pow2z q11EdgeEndpoint0082P06LogK) = q11EdgeEndpoint0082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpoint0082P06LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P06LogArgument = N3.frac (772641) (390625) := by simp only [q11EdgeEndpoint0082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (772641 : Int) * 1 * (781250 : Int) = (772641 : Int) * 390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06LogArgument / pow2z q11EdgeEndpoint0082P06LogK) = N3.frac (772641) (781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781250 : Nat) := by decide +kernel
  have hInt17 : ((1087395537404 : Int)-1) * 781250 < (772641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (772641 : Int) * 1099511627776 ≤ (1087395537404 : Int) * 781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082P06LogArgument / pow2z q11EdgeEndpoint0082P06LogK)) = N3.frac (1087395537404) 1099511627776 := root129_rup_cert (1087395537404 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P06LogUp = N3.frac (271848884351) (274877906944) := by simp only [q11EdgeEndpoint0082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1087395537404 : Int) * 274877906944 = (271848884351 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082P06LogArgument / pow2z q11EdgeEndpoint0082P06LogK)) = q11EdgeEndpoint0082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P06LogY_exact : logCoordinate q11EdgeEndpoint0082P06LogDown = q11EdgeEndpoint0082P06LogY := by
  have hBridge1 : q11EdgeEndpoint0082P06LogDown = N3.frac (1087395537403) (1099511627776) := by simp only [q11EdgeEndpoint0082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1087395537403 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12116090373 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082P06LogDown - (1 : Rat)) = N3.frac (-12116090373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1087395537403 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186907165179 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082P06LogDown + (1 : Rat)) = N3.frac (2186907165179) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-12116090373 : Int) * 1099511627776 * (2186907165179 : Int) = (-12116090373 : Int) * 1099511627776 * (2186907165179 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082P06LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P06LogDown + (1 : Rat))) = N3.frac (-12116090373) (2186907165179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082P06LogDown = ((q11EdgeEndpoint0082P06LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082P06LogDown = N3.frac (-12116090373) (2186907165179) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-12116090373 : Int) * 2186907165179 = (-12116090373 : Int) * 2186907165179 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082P06LogDown = q11EdgeEndpoint0082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082P06LogH0 : Rat := ((963315721593650420499968691853776828529813889298560430051085842453845750155246056726225419929226599226904607071290891379440812 : Rat) / 963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385)
def q11EdgeEndpoint0082P06LogH1 : Rat := ((201424135337177261250894843618556916425181960610927518496695064006511692251911403647627052915443548289 : Rat) / 604261277172784497814964517187839127348555168347827486525408365391045756668628813875845489120715793955)
def q11EdgeEndpoint0082P06LogH2 : Rat := ((8423301233333537961303056235461478793485805001388762656684986241230867556192 : Rat) / 42115582767539259231948774913504825884643351667405009388229299728093935144585)
def q11EdgeEndpoint0082P06LogH3 : Rat := ((251607998807197559030439436704976633333085325165895 : Rat) / 1761213943890300650711703249588275210976158612157437)
def q11EdgeEndpoint0082P06LogH4 : Rat := ((52609513637037090220634612 : Rat) / 473473731962013749020102059)
def q11EdgeEndpoint0082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P06LogP1 : Rat := ((146799645926703279129 : Rat) / 4782562949111249990102041)
def q11EdgeEndpoint0082P06LogP2 : Rat := ((21550136044205450651725185958441286998641 : Rat) / 22872908362211696762489652592055522220469592365681)
def q11EdgeEndpoint0082P06LogP3 : Rat := ((3163552340961646200579523554587085653388461661704609266663689 : Rat) / 109391124071530543459607207567545002297774939395857167242154025267776454921)
def q11EdgeEndpoint0082P06LogP4 : Rat := ((464408363523762948926054651381510833670365523625025667164501570781325581935846881 : Rat) / 523169936946133764341960620941852058310437375192924230757929320684888101011799838853545878026593761)
def q11EdgeEndpoint0082P06LogP5 : Rat := ((68174983330688103298901752156454344326372725452959114470977391960775517165526446282480717334347046649 : Rat) / 2502093156527448200446701027091161048622278166372534253755093366012923646887673781305827542191464215784615639585024043966201)
def q11EdgeEndpoint0082P06LogP6 : Rat := ((10008063414003911777115685609487218353609168163404123475379897159490525076265683255533924269572645333323199594725031088721 : Rat) / 11966418025632989103871180716256862903151558269717967177591102310708835855976375369020321622214231643799596642409429260047455404406643860058345116241)
theorem q11EdgeEndpoint0082P06LogH6_exact : hsum (q11EdgeEndpoint0082P06LogY ^ 2) 6 0 = q11EdgeEndpoint0082P06LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge8 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082P06LogH5_exact : hsum (q11EdgeEndpoint0082P06LogY ^ 2) 5 1 = q11EdgeEndpoint0082P06LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge8 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (146799645926703279129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4782562949111249990102041 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH6)) = q11EdgeEndpoint0082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P06LogY ^ 2) 5 0 q11EdgeEndpoint0082P06LogH6 q11EdgeEndpoint0082P06LogH5 q11EdgeEndpoint0082P06LogH6_exact hBridge32
theorem q11EdgeEndpoint0082P06LogH4_exact : hsum (q11EdgeEndpoint0082P06LogY ^ 2) 4 2 = q11EdgeEndpoint0082P06LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge8 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P06LogH4 = N3.frac (52609513637037090220634612) (473473731962013749020102059) := by simp only [q11EdgeEndpoint0082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52608192440223749891122451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (146799645926703279129 : Int) * (1 : Int) * (52608192440223749891122451 : Int) = (146799645926703279129 : Int) * 4782562949111249990102041 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH5) = N3.frac (146799645926703279129) (52608192440223749891122451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52608192440223749891122451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (473473731962013749020102059 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52608192440223749891122451 + (146799645926703279129 : Int) * 9) * (473473731962013749020102059 : Int) = (52609513637037090220634612 : Int) * 9 * 52608192440223749891122451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH5)) = N3.frac (52609513637037090220634612) (473473731962013749020102059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473473731962013749020102059 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (473473731962013749020102059 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52609513637037090220634612 : Int) * 473473731962013749020102059 = (52609513637037090220634612 : Int) * 473473731962013749020102059 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH5)) = q11EdgeEndpoint0082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P06LogY ^ 2) 4 1 q11EdgeEndpoint0082P06LogH5 q11EdgeEndpoint0082P06LogH4 q11EdgeEndpoint0082P06LogH5_exact hBridge32
theorem q11EdgeEndpoint0082P06LogH3_exact : hsum (q11EdgeEndpoint0082P06LogY ^ 2) 3 3 = q11EdgeEndpoint0082P06LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge8 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P06LogH3 = N3.frac (251607998807197559030439436704976633333085325165895) (1761213943890300650711703249588275210976158612157437) := by simp only [q11EdgeEndpoint0082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P06LogH4 = N3.frac (52609513637037090220634612) (473473731962013749020102059) := by simp only [q11EdgeEndpoint0082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (473473731962013749020102059 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (251601991984328664387386178512610744425165516022491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (146799645926703279129 : Int) * (52609513637037090220634612 : Int) * (251601991984328664387386178512610744425165516022491 : Int) = (858117552699234721894027480841272559972734772 : Int) * 4782562949111249990102041 * 473473731962013749020102059 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH4) = N3.frac (858117552699234721894027480841272559972734772) (251601991984328664387386178512610744425165516022491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (251601991984328664387386178512610744425165516022491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1761213943890300650711703249588275210976158612157437 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 251601991984328664387386178512610744425165516022491 + (858117552699234721894027480841272559972734772 : Int) * 7) * (1761213943890300650711703249588275210976158612157437 : Int) = (251607998807197559030439436704976633333085325165895 : Int) * 7 * 251601991984328664387386178512610744425165516022491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH4)) = N3.frac (251607998807197559030439436704976633333085325165895) (1761213943890300650711703249588275210976158612157437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1761213943890300650711703249588275210976158612157437 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1761213943890300650711703249588275210976158612157437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (251607998807197559030439436704976633333085325165895 : Int) * 1761213943890300650711703249588275210976158612157437 = (251607998807197559030439436704976633333085325165895 : Int) * 1761213943890300650711703249588275210976158612157437 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH4)) = q11EdgeEndpoint0082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P06LogY ^ 2) 3 2 q11EdgeEndpoint0082P06LogH4 q11EdgeEndpoint0082P06LogH3 q11EdgeEndpoint0082P06LogH4_exact hBridge32
theorem q11EdgeEndpoint0082P06LogH2_exact : hsum (q11EdgeEndpoint0082P06LogY ^ 2) 2 4 = q11EdgeEndpoint0082P06LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge8 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P06LogH2 = N3.frac (8423301233333537961303056235461478793485805001388762656684986241230867556192) (42115582767539259231948774913504825884643351667405009388229299728093935144585) := by simp only [q11EdgeEndpoint0082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P06LogH3 = N3.frac (251607998807197559030439436704976633333085325165895) (1761213943890300650711703249588275210976158612157437) := by simp only [q11EdgeEndpoint0082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1761213943890300650711703249588275210976158612157437 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8423116553507851846389754982700965176928670333481001877645859945618787028917 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (146799645926703279129 : Int) * (251607998807197559030439436704976633333085325165895 : Int) * (8423116553507851846389754982700965176928670333481001877645859945618787028917 : Int) = (36935965137222982660250552102723311426933581552155807825259122416105455 : Int) * 4782562949111249990102041 * 1761213943890300650711703249588275210976158612157437 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH3) = N3.frac (36935965137222982660250552102723311426933581552155807825259122416105455) (8423116553507851846389754982700965176928670333481001877645859945618787028917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8423116553507851846389754982700965176928670333481001877645859945618787028917 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (42115582767539259231948774913504825884643351667405009388229299728093935144585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8423116553507851846389754982700965176928670333481001877645859945618787028917 + (36935965137222982660250552102723311426933581552155807825259122416105455 : Int) * 5) * (42115582767539259231948774913504825884643351667405009388229299728093935144585 : Int) = (8423301233333537961303056235461478793485805001388762656684986241230867556192 : Int) * 5 * 8423116553507851846389754982700965176928670333481001877645859945618787028917 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH3)) = N3.frac (8423301233333537961303056235461478793485805001388762656684986241230867556192) (42115582767539259231948774913504825884643351667405009388229299728093935144585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42115582767539259231948774913504825884643351667405009388229299728093935144585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42115582767539259231948774913504825884643351667405009388229299728093935144585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8423301233333537961303056235461478793485805001388762656684986241230867556192 : Int) * 42115582767539259231948774913504825884643351667405009388229299728093935144585 = (8423301233333537961303056235461478793485805001388762656684986241230867556192 : Int) * 42115582767539259231948774913504825884643351667405009388229299728093935144585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH3)) = q11EdgeEndpoint0082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P06LogY ^ 2) 2 3 q11EdgeEndpoint0082P06LogH3 q11EdgeEndpoint0082P06LogH2 q11EdgeEndpoint0082P06LogH3_exact hBridge32
theorem q11EdgeEndpoint0082P06LogH1_exact : hsum (q11EdgeEndpoint0082P06LogY ^ 2) 1 5 = q11EdgeEndpoint0082P06LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge8 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P06LogH1 = N3.frac (201424135337177261250894843618556916425181960610927518496695064006511692251911403647627052915443548289) (604261277172784497814964517187839127348555168347827486525408365391045756668628813875845489120715793955) := by simp only [q11EdgeEndpoint0082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P06LogH2 = N3.frac (8423301233333537961303056235461478793485805001388762656684986241230867556192) (42115582767539259231948774913504825884643351667405009388229299728093935144585) := by simp only [q11EdgeEndpoint0082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42115582767539259231948774913504825884643351667405009388229299728093935144585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (201420425724261499271654839062613042449518389449275828841802788463681918889542937958615163040238597985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (146799645926703279129 : Int) * (8423301233333537961303056235461478793485805001388762656684986241230867556192 : Int) * (201420425724261499271654839062613042449518389449275828841802788463681918889542937958615163040238597985 : Int) = (1236537638587326413334851981291325221190387217229884964091847609924454122821896337296625068316768 : Int) * 4782562949111249990102041 * 42115582767539259231948774913504825884643351667405009388229299728093935144585 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH2) = N3.frac (1236537638587326413334851981291325221190387217229884964091847609924454122821896337296625068316768) (201420425724261499271654839062613042449518389449275828841802788463681918889542937958615163040238597985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (201420425724261499271654839062613042449518389449275828841802788463681918889542937958615163040238597985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (604261277172784497814964517187839127348555168347827486525408365391045756668628813875845489120715793955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 201420425724261499271654839062613042449518389449275828841802788463681918889542937958615163040238597985 + (1236537638587326413334851981291325221190387217229884964091847609924454122821896337296625068316768 : Int) * 3) * (604261277172784497814964517187839127348555168347827486525408365391045756668628813875845489120715793955 : Int) = (201424135337177261250894843618556916425181960610927518496695064006511692251911403647627052915443548289 : Int) * 3 * 201420425724261499271654839062613042449518389449275828841802788463681918889542937958615163040238597985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH2)) = N3.frac (201424135337177261250894843618556916425181960610927518496695064006511692251911403647627052915443548289) (604261277172784497814964517187839127348555168347827486525408365391045756668628813875845489120715793955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (604261277172784497814964517187839127348555168347827486525408365391045756668628813875845489120715793955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (604261277172784497814964517187839127348555168347827486525408365391045756668628813875845489120715793955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (201424135337177261250894843618556916425181960610927518496695064006511692251911403647627052915443548289 : Int) * 604261277172784497814964517187839127348555168347827486525408365391045756668628813875845489120715793955 = (201424135337177261250894843618556916425181960610927518496695064006511692251911403647627052915443548289 : Int) * 604261277172784497814964517187839127348555168347827486525408365391045756668628813875845489120715793955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH2)) = q11EdgeEndpoint0082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P06LogY ^ 2) 1 4 q11EdgeEndpoint0082P06LogH2 q11EdgeEndpoint0082P06LogH1 q11EdgeEndpoint0082P06LogH2_exact hBridge32
theorem q11EdgeEndpoint0082P06LogH0_exact : hsum (q11EdgeEndpoint0082P06LogY ^ 2) 0 6 = q11EdgeEndpoint0082P06LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge8 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P06LogH0 = N3.frac (963315721593650420499968691853776828529813889298560430051085842453845750155246056726225419929226599226904607071290891379440812) (963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385) := by simp only [q11EdgeEndpoint0082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P06LogH1 = N3.frac (201424135337177261250894843618556916425181960610927518496695064006511692251911403647627052915443548289) (604261277172784497814964517187839127348555168347827486525408365391045756668628813875845489120715793955) := by simp only [q11EdgeEndpoint0082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (604261277172784497814964517187839127348555168347827486525408365391045756668628813875845489120715793955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (146799645926703279129 : Int) * (201424135337177261250894843618556916425181960610927518496695064006511692251911403647627052915443548289 : Int) * (963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 : Int) = (9856330582863327988796423679824810236795245134742355374896538870146103491650923481816185512876149827585831056634452453427 : Int) * 4782562949111249990102041 * 604261277172784497814964517187839127348555168347827486525408365391045756668628813875845489120715793955 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH1) = N3.frac (9856330582863327988796423679824810236795245134742355374896538870146103491650923481816185512876149827585831056634452453427) (963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 + (9856330582863327988796423679824810236795245134742355374896538870146103491650923481816185512876149827585831056634452453427 : Int) * 1) * (963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 : Int) = (963315721593650420499968691853776828529813889298560430051085842453845750155246056726225419929226599226904607071290891379440812 : Int) * 1 * 963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH1)) = N3.frac (963315721593650420499968691853776828529813889298560430051085842453845750155246056726225419929226599226904607071290891379440812) (963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (963315721593650420499968691853776828529813889298560430051085842453845750155246056726225419929226599226904607071290891379440812 : Int) * 963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 = (963315721593650420499968691853776828529813889298560430051085842453845750155246056726225419929226599226904607071290891379440812 : Int) * 963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P06LogY ^ 2) * q11EdgeEndpoint0082P06LogH1)) = q11EdgeEndpoint0082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P06LogY ^ 2) 0 5 q11EdgeEndpoint0082P06LogH1 q11EdgeEndpoint0082P06LogH0 q11EdgeEndpoint0082P06LogH1_exact hBridge32
theorem q11EdgeEndpoint0082P06LogP0_exact : (q11EdgeEndpoint0082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P06LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P06LogP1_exact : (q11EdgeEndpoint0082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P06LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogP1 = N3.frac (146799645926703279129) (4782562949111249990102041) := by simp only [q11EdgeEndpoint0082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge10 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (146799645926703279129 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 1 * 4782562949111249990102041 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06LogP0 * (q11EdgeEndpoint0082P06LogY ^ 2)) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (146799645926703279129 : Int) * 4782562949111249990102041 = (146799645926703279129 : Int) * 4782562949111249990102041 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P06LogP0 * (q11EdgeEndpoint0082P06LogY ^ 2)) = q11EdgeEndpoint0082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P06LogY ^ 2) 0 q11EdgeEndpoint0082P06LogP0 q11EdgeEndpoint0082P06LogP1 q11EdgeEndpoint0082P06LogP0_exact hBridge19
theorem q11EdgeEndpoint0082P06LogP2_exact : (q11EdgeEndpoint0082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P06LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogP2 = N3.frac (21550136044205450651725185958441286998641) (22872908362211696762489652592055522220469592365681) := by simp only [q11EdgeEndpoint0082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P06LogP1 = N3.frac (146799645926703279129) (4782562949111249990102041) := by simp only [q11EdgeEndpoint0082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge10 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge9.trans hBridge8
  have hInt11 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22872908362211696762489652592055522220469592365681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (146799645926703279129 : Int) * (146799645926703279129 : Int) * (22872908362211696762489652592055522220469592365681 : Int) = (21550136044205450651725185958441286998641 : Int) * 4782562949111249990102041 * 4782562949111249990102041 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06LogP1 * (q11EdgeEndpoint0082P06LogY ^ 2)) = N3.frac (21550136044205450651725185958441286998641) (22872908362211696762489652592055522220469592365681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22872908362211696762489652592055522220469592365681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22872908362211696762489652592055522220469592365681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21550136044205450651725185958441286998641 : Int) * 22872908362211696762489652592055522220469592365681 = (21550136044205450651725185958441286998641 : Int) * 22872908362211696762489652592055522220469592365681 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P06LogP1 * (q11EdgeEndpoint0082P06LogY ^ 2)) = q11EdgeEndpoint0082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P06LogY ^ 2) 1 q11EdgeEndpoint0082P06LogP1 q11EdgeEndpoint0082P06LogP2 q11EdgeEndpoint0082P06LogP1_exact hBridge19
theorem q11EdgeEndpoint0082P06LogP3_exact : (q11EdgeEndpoint0082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P06LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogP3 = N3.frac (3163552340961646200579523554587085653388461661704609266663689) (109391124071530543459607207567545002297774939395857167242154025267776454921) := by simp only [q11EdgeEndpoint0082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P06LogP2 = N3.frac (21550136044205450651725185958441286998641) (22872908362211696762489652592055522220469592365681) := by simp only [q11EdgeEndpoint0082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge10 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge9.trans hBridge8
  have hInt11 : (22872908362211696762489652592055522220469592365681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (109391124071530543459607207567545002297774939395857167242154025267776454921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21550136044205450651725185958441286998641 : Int) * (146799645926703279129 : Int) * (109391124071530543459607207567545002297774939395857167242154025267776454921 : Int) = (3163552340961646200579523554587085653388461661704609266663689 : Int) * 22872908362211696762489652592055522220469592365681 * 4782562949111249990102041 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06LogP2 * (q11EdgeEndpoint0082P06LogY ^ 2)) = N3.frac (3163552340961646200579523554587085653388461661704609266663689) (109391124071530543459607207567545002297774939395857167242154025267776454921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109391124071530543459607207567545002297774939395857167242154025267776454921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (109391124071530543459607207567545002297774939395857167242154025267776454921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3163552340961646200579523554587085653388461661704609266663689 : Int) * 109391124071530543459607207567545002297774939395857167242154025267776454921 = (3163552340961646200579523554587085653388461661704609266663689 : Int) * 109391124071530543459607207567545002297774939395857167242154025267776454921 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P06LogP2 * (q11EdgeEndpoint0082P06LogY ^ 2)) = q11EdgeEndpoint0082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P06LogY ^ 2) 2 q11EdgeEndpoint0082P06LogP2 q11EdgeEndpoint0082P06LogP3 q11EdgeEndpoint0082P06LogP2_exact hBridge19
theorem q11EdgeEndpoint0082P06LogP4_exact : (q11EdgeEndpoint0082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P06LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogP4 = N3.frac (464408363523762948926054651381510833670365523625025667164501570781325581935846881) (523169936946133764341960620941852058310437375192924230757929320684888101011799838853545878026593761) := by simp only [q11EdgeEndpoint0082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P06LogP3 = N3.frac (3163552340961646200579523554587085653388461661704609266663689) (109391124071530543459607207567545002297774939395857167242154025267776454921) := by simp only [q11EdgeEndpoint0082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge10 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge9.trans hBridge8
  have hInt11 : (109391124071530543459607207567545002297774939395857167242154025267776454921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (523169936946133764341960620941852058310437375192924230757929320684888101011799838853545878026593761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3163552340961646200579523554587085653388461661704609266663689 : Int) * (146799645926703279129 : Int) * (523169936946133764341960620941852058310437375192924230757929320684888101011799838853545878026593761 : Int) = (464408363523762948926054651381510833670365523625025667164501570781325581935846881 : Int) * 109391124071530543459607207567545002297774939395857167242154025267776454921 * 4782562949111249990102041 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06LogP3 * (q11EdgeEndpoint0082P06LogY ^ 2)) = N3.frac (464408363523762948926054651381510833670365523625025667164501570781325581935846881) (523169936946133764341960620941852058310437375192924230757929320684888101011799838853545878026593761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523169936946133764341960620941852058310437375192924230757929320684888101011799838853545878026593761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (523169936946133764341960620941852058310437375192924230757929320684888101011799838853545878026593761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (464408363523762948926054651381510833670365523625025667164501570781325581935846881 : Int) * 523169936946133764341960620941852058310437375192924230757929320684888101011799838853545878026593761 = (464408363523762948926054651381510833670365523625025667164501570781325581935846881 : Int) * 523169936946133764341960620941852058310437375192924230757929320684888101011799838853545878026593761 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P06LogP3 * (q11EdgeEndpoint0082P06LogY ^ 2)) = q11EdgeEndpoint0082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P06LogY ^ 2) 3 q11EdgeEndpoint0082P06LogP3 q11EdgeEndpoint0082P06LogP4 q11EdgeEndpoint0082P06LogP3_exact hBridge19
theorem q11EdgeEndpoint0082P06LogP5_exact : (q11EdgeEndpoint0082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P06LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogP5 = N3.frac (68174983330688103298901752156454344326372725452959114470977391960775517165526446282480717334347046649) (2502093156527448200446701027091161048622278166372534253755093366012923646887673781305827542191464215784615639585024043966201) := by simp only [q11EdgeEndpoint0082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P06LogP4 = N3.frac (464408363523762948926054651381510833670365523625025667164501570781325581935846881) (523169936946133764341960620941852058310437375192924230757929320684888101011799838853545878026593761) := by simp only [q11EdgeEndpoint0082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge10 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge9.trans hBridge8
  have hInt11 : (523169936946133764341960620941852058310437375192924230757929320684888101011799838853545878026593761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2502093156527448200446701027091161048622278166372534253755093366012923646887673781305827542191464215784615639585024043966201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (464408363523762948926054651381510833670365523625025667164501570781325581935846881 : Int) * (146799645926703279129 : Int) * (2502093156527448200446701027091161048622278166372534253755093366012923646887673781305827542191464215784615639585024043966201 : Int) = (68174983330688103298901752156454344326372725452959114470977391960775517165526446282480717334347046649 : Int) * 523169936946133764341960620941852058310437375192924230757929320684888101011799838853545878026593761 * 4782562949111249990102041 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06LogP4 * (q11EdgeEndpoint0082P06LogY ^ 2)) = N3.frac (68174983330688103298901752156454344326372725452959114470977391960775517165526446282480717334347046649) (2502093156527448200446701027091161048622278166372534253755093366012923646887673781305827542191464215784615639585024043966201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2502093156527448200446701027091161048622278166372534253755093366012923646887673781305827542191464215784615639585024043966201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2502093156527448200446701027091161048622278166372534253755093366012923646887673781305827542191464215784615639585024043966201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68174983330688103298901752156454344326372725452959114470977391960775517165526446282480717334347046649 : Int) * 2502093156527448200446701027091161048622278166372534253755093366012923646887673781305827542191464215784615639585024043966201 = (68174983330688103298901752156454344326372725452959114470977391960775517165526446282480717334347046649 : Int) * 2502093156527448200446701027091161048622278166372534253755093366012923646887673781305827542191464215784615639585024043966201 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P06LogP4 * (q11EdgeEndpoint0082P06LogY ^ 2)) = q11EdgeEndpoint0082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P06LogY ^ 2) 4 q11EdgeEndpoint0082P06LogP4 q11EdgeEndpoint0082P06LogP5 q11EdgeEndpoint0082P06LogP4_exact hBridge19
theorem q11EdgeEndpoint0082P06LogP6_exact : (q11EdgeEndpoint0082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P06LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082P06LogP6 = N3.frac (10008063414003911777115685609487218353609168163404123475379897159490525076265683255533924269572645333323199594725031088721) (11966418025632989103871180716256862903151558269717967177591102310708835855976375369020321622214231643799596642409429260047455404406643860058345116241) := by simp only [q11EdgeEndpoint0082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P06LogP5 = N3.frac (68174983330688103298901752156454344326372725452959114470977391960775517165526446282480717334347046649) (2502093156527448200446701027091161048622278166372534253755093366012923646887673781305827542191464215784615639585024043966201) := by simp only [q11EdgeEndpoint0082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge10 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge9.trans hBridge8
  have hInt11 : (2502093156527448200446701027091161048622278166372534253755093366012923646887673781305827542191464215784615639585024043966201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11966418025632989103871180716256862903151558269717967177591102310708835855976375369020321622214231643799596642409429260047455404406643860058345116241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68174983330688103298901752156454344326372725452959114470977391960775517165526446282480717334347046649 : Int) * (146799645926703279129 : Int) * (11966418025632989103871180716256862903151558269717967177591102310708835855976375369020321622214231643799596642409429260047455404406643860058345116241 : Int) = (10008063414003911777115685609487218353609168163404123475379897159490525076265683255533924269572645333323199594725031088721 : Int) * 2502093156527448200446701027091161048622278166372534253755093366012923646887673781305827542191464215784615639585024043966201 * 4782562949111249990102041 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06LogP5 * (q11EdgeEndpoint0082P06LogY ^ 2)) = N3.frac (10008063414003911777115685609487218353609168163404123475379897159490525076265683255533924269572645333323199594725031088721) (11966418025632989103871180716256862903151558269717967177591102310708835855976375369020321622214231643799596642409429260047455404406643860058345116241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11966418025632989103871180716256862903151558269717967177591102310708835855976375369020321622214231643799596642409429260047455404406643860058345116241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11966418025632989103871180716256862903151558269717967177591102310708835855976375369020321622214231643799596642409429260047455404406643860058345116241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10008063414003911777115685609487218353609168163404123475379897159490525076265683255533924269572645333323199594725031088721 : Int) * 11966418025632989103871180716256862903151558269717967177591102310708835855976375369020321622214231643799596642409429260047455404406643860058345116241 = (10008063414003911777115685609487218353609168163404123475379897159490525076265683255533924269572645333323199594725031088721 : Int) * 11966418025632989103871180716256862903151558269717967177591102310708835855976375369020321622214231643799596642409429260047455404406643860058345116241 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P06LogP5 * (q11EdgeEndpoint0082P06LogY ^ 2)) = q11EdgeEndpoint0082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P06LogY ^ 2) 5 q11EdgeEndpoint0082P06LogP5 q11EdgeEndpoint0082P06LogP6 q11EdgeEndpoint0082P06LogP5_exact hBridge19
def q11EdgeEndpoint0082P06LogPositive : QI := ⟨((749940043155 : Rat) / 1099511627776), ((749940043157 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpoint0082P06LogPositive_exact : logPos q11EdgeEndpoint0082P06LogArgument q11EdgeEndpoint0082P06LogK = q11EdgeEndpoint0082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082P06LogArgument q11EdgeEndpoint0082P06LogK q11EdgeEndpoint0082P06LogDown q11EdgeEndpoint0082P06LogUp q11EdgeEndpoint0082P06LogY q11EdgeEndpoint0082P06LogH0 q11EdgeEndpoint0082P06LogP6 q11EdgeEndpoint0082P06LogPositive
    q11EdgeEndpoint0082P06LogDown_exact q11EdgeEndpoint0082P06LogUp_exact q11EdgeEndpoint0082P06LogY_exact q11EdgeEndpoint0082P06LogH0_exact q11EdgeEndpoint0082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P06LogDown = N3.frac (1087395537403) (1099511627776) := by simp only [q11EdgeEndpoint0082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P06LogUp = N3.frac (271848884351) (274877906944) := by simp only [q11EdgeEndpoint0082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P06LogY = N3.frac (-12116090373) (2186907165179) := by simp only [q11EdgeEndpoint0082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P06LogH0 = N3.frac (963315721593650420499968691853776828529813889298560430051085842453845750155246056726225419929226599226904607071290891379440812) (963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385) := by simp only [q11EdgeEndpoint0082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082P06LogP6 = N3.frac (10008063414003911777115685609487218353609168163404123475379897159490525076265683255533924269572645333323199594725031088721) (11966418025632989103871180716256862903151558269717967177591102310708835855976375369020321622214231643799596642409429260047455404406643860058345116241) := by simp only [q11EdgeEndpoint0082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1087395537403 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186907165179 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-12116090373 : Int) * 1 < (0 : Int) * 2186907165179 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpoint0082P06LogY) = N3.frac (12116090373) (2186907165179) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12116090373) (2186907165179))
  have hInt18 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-12116090373 : Int) * (963315721593650420499968691853776828529813889298560430051085842453845750155246056726225419929226599226904607071290891379440812 : Int) * (2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915 : Int) = (-11671620340560376077747072514170948955840549807611975749300701073951635190282940003346831707032384740228628152325815293725031512396502876 : Int) * 2186907165179 * 963305865263067557171979895430097003719577094053425687695710945914975604051754405802743603743713723077077021240234256926987385 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogH0) = N3.frac (-11671620340560376077747072514170948955840549807611975749300701073951635190282940003346831707032384740228628152325815293725031512396502876) (2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-11671620340560376077747072514170948955840549807611975749300701073951635190282940003346831707032384740228628152325815293725031512396502876 : Int) * (2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915 : Int) = (-23343240681120752155494145028341897911681099615223951498601402147903270380565880006693663414064769480457256304651630587450063024793005752 : Int) * 1 * 2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogH0)) = N3.frac (-23343240681120752155494145028341897911681099615223951498601402147903270380565880006693663414064769480457256304651630587450063024793005752) (2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11966418025632989103871180716256862903151558269717967177591102310708835855976375369020321622214231643799596642409429260047455404406643860058345116241 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26169445321783926358211119394984906811534822320625353880188325208326016675860524983459831577279363917171413185635251511349716301463356548553641503700644542572139 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12116090373 : Int) * (10008063414003911777115685609487218353609168163404123475379897159490525076265683255533924269572645333323199594725031088721 : Int) * (26169445321783926358211119394984906811534822320625353880188325208326016675860524983459831577279363917171413185635251511349716301463356548553641503700644542572139 : Int) = (121258600782786308867052680120402723760712952189158791348553674491833196461257735682641878817480184947220594707205450756178216982933 : Int) * 2186907165179 * 11966418025632989103871180716256862903151558269717967177591102310708835855976375369020321622214231643799596642409429260047455404406643860058345116241 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpoint0082P06LogY) * q11EdgeEndpoint0082P06LogP6) = N3.frac (121258600782786308867052680120402723760712952189158791348553674491833196461257735682641878817480184947220594707205450756178216982933) (26169445321783926358211119394984906811534822320625353880188325208326016675860524983459831577279363917171413185635251511349716301463356548553641503700644542572139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2186907165179 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-12116090373 : Int) * (-12116090373 : Int) * (4782562949111249990102041 : Int) = (146799645926703279129 : Int) * 2186907165179 * 2186907165179 := by decide +kernel
  have hBridge37 : (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) = N3.frac (146799645926703279129) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpoint0082P06LogY ^ 2) = (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogY) := pow_two q11EdgeEndpoint0082P06LogY
  have hBridge39 : (q11EdgeEndpoint0082P06LogY ^ 2) = N3.frac (146799645926703279129) (4782562949111249990102041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4782562949111249990102041 - (146799645926703279129 : Int) * 1) * (4782562949111249990102041 : Int) = (4782416149465323286822912 : Int) * 1 * 4782562949111249990102041 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpoint0082P06LogY ^ 2)) = N3.frac (4782416149465323286822912) (4782562949111249990102041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26169445321783926358211119394984906811534822320625353880188325208326016675860524983459831577279363917171413185635251511349716301463356548553641503700644542572139 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4782562949111249990102041 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (26168642056809013690578970384705744810288746332903604862174287694687279436888995872183293812165839524446914141737974852414876050158103196034640691746598811598848 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4782416149465323286822912 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (121258600782786308867052680120402723760712952189158791348553674491833196461257735682641878817480184947220594707205450756178216982933 : Int) * 4782562949111249990102041 * (26168642056809013690578970384705744810288746332903604862174287694687279436888995872183293812165839524446914141737974852414876050158103196034640691746598811598848 : Int) = (121258600782786308867052680120402723760712952189158791348553674491833196461257735682641878817480184947220594707205450756178216982933 : Int) * 26169445321783926358211119394984906811534822320625353880188325208326016675860524983459831577279363917171413185635251511349716301463356548553641503700644542572139 * (4782416149465323286822912 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpoint0082P06LogY) * q11EdgeEndpoint0082P06LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P06LogY ^ 2))) = N3.frac (121258600782786308867052680120402723760712952189158791348553674491833196461257735682641878817480184947220594707205450756178216982933) (26168642056809013690578970384705744810288746332903604862174287694687279436888995872183293812165839524446914141737974852414876050158103196034640691746598811598848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (26168642056809013690578970384705744810288746332903604862174287694687279436888995872183293812165839524446914141737974852414876050158103196034640691746598811598848 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (13084321028404506845289485192352872405144373166451802431087143847343639718444497936091646906082919762223457070868987426207438025079051598017320345873299405799424 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (121258600782786308867052680120402723760712952189158791348553674491833196461257735682641878817480184947220594707205450756178216982933 : Int) * (13084321028404506845289485192352872405144373166451802431087143847343639718444497936091646906082919762223457070868987426207438025079051598017320345873299405799424 : Int) = (121258600782786308867052680120402723760712952189158791348553674491833196461257735682641878817480184947220594707205450756178216982933 : Int) * 1 * 26168642056809013690578970384705744810288746332903604862174287694687279436888995872183293812165839524446914141737974852414876050158103196034640691746598811598848 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpoint0082P06LogY) * q11EdgeEndpoint0082P06LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P06LogY ^ 2)))) = N3.frac (121258600782786308867052680120402723760712952189158791348553674491833196461257735682641878817480184947220594707205450756178216982933) (13084321028404506845289485192352872405144373166451802431087143847343639718444497936091646906082919762223457070868987426207438025079051598017320345873299405799424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeEndpoint0082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeEndpoint0082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeEndpoint0082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpoint0082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((271848884351 : Int) * 1099511627776 - (1087395537403 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeEndpoint0082P06LogUp - q11EdgeEndpoint0082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1087395537403 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1087395537403 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1087395537403 : Int) = (1 : Int) * 1099511627776 * (1087395537403 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P06LogUp - q11EdgeEndpoint0082P06LogDown) / q11EdgeEndpoint0082P06LogDown) = N3.frac (1) (1087395537403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (13084321028404506845289485192352872405144373166451802431087143847343639718444497936091646906082919762223457070868987426207438025079051598017320345873299405799424 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-23343240681120752155494145028341897911681099615223951498601402147903270380565880006693663414064769480457256304651630587450063024793005752 : Int) * 13084321028404506845289485192352872405144373166451802431087143847343639718444497936091646906082919762223457070868987426207438025079051598017320345873299405799424 - (121258600782786308867052680120402723760712952189158791348553674491833196461257735682641878817480184947220594707205450756178216982933 : Int) * 2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915) * (719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320 : Int) = (-7974077943874842714735655555930574056072081236204153610182918258980132940776485319197221087551001105267748002150429964213574005755826595196169521460945007017731 : Int) * 2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915 * 13084321028404506845289485192352872405144373166451802431087143847343639718444497936091646906082919762223457070868987426207438025079051598017320345873299405799424 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P06LogY) * q11EdgeEndpoint0082P06LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P06LogY ^ 2))))) = N3.frac (-7974077943874842714735655555930574056072081236204153610182918258980132940776485319197221087551001105267748002150429964213574005755826595196169521460945007017731) (719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpoint0082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (68629995018219745301334541852894590595525791564450181361178675804510134173817385338310296996551569645146383180407934993878277910170348919959318067839762432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-7974077943874842714735655555930574056072081236204153610182918258980132940776485319197221087551001105267748002150429964213574005755826595196169521460945007017731 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320) * (68629995018219745301334541852894590595525791564450181361178675804510134173817385338310296996551569645146383180407934993878277910170348919959318067839762432000000000000000000000 : Int) = (46810220215512609253674285328583057246791352725272387751073659648832030670922432751007499956366783883698144858465087767731921605038431755628637149761876352322120259722217500269 : Int) * 719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P06LogY) * q11EdgeEndpoint0082P06LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P06LogY ^ 2))))) + ((q11EdgeEndpoint0082P06LogK : Rat) * L2.lo)) = N3.frac (46810220215512609253674285328583057246791352725272387751073659648832030670922432751007499956366783883698144858465087767731921605038431755628637149761876352322120259722217500269) (68629995018219745301334541852894590595525791564450181361178675804510134173817385338310296996551569645146383180407934993878277910170348919959318067839762432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (13084321028404506845289485192352872405144373166451802431087143847343639718444497936091646906082919762223457070868987426207438025079051598017320345873299405799424 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-23343240681120752155494145028341897911681099615223951498601402147903270380565880006693663414064769480457256304651630587450063024793005752 : Int) * 13084321028404506845289485192352872405144373166451802431087143847343639718444497936091646906082919762223457070868987426207438025079051598017320345873299405799424 + (121258600782786308867052680120402723760712952189158791348553674491833196461257735682641878817480184947220594707205450756178216982933 : Int) * 2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915) * (719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320 : Int) = (-7974077943874842714735655542592127969965587260828358796938618645301708199969018270856316893449349494529397077059823294290753661561561177403569938281341138895101 : Int) * 2106660499002758800540539063285814295361362161421119829052365805487919888619765373995601602323739469776210341437922269554081526111044266915 * 13084321028404506845289485192352872405144373166451802431087143847343639718444497936091646906082919762223457070868987426207438025079051598017320345873299405799424 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P06LogY) * q11EdgeEndpoint0082P06LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P06LogY ^ 2))))) = N3.frac (-7974077943874842714735655542592127969965587260828358796938618645301708199969018270856316893449349494529397077059823294290753661561561177403569938281341138895101) (719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1087395537403 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-7974077943874842714735655542592127969965587260828358796938618645301708199969018270856316893449349494529397077059823294290753661561561177403569938281341138895101 : Int) * 1087395537403 + (1 : Int) * 719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320) * (719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320 : Int) = (-7974077943213043367755677327307260137351330130821952580869821750254246033587354216387573223652462254862148903190971812303618044689341627563865787182225632657661 : Int) * 719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320 * 1087395537403 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P06LogY) * q11EdgeEndpoint0082P06LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P06LogY ^ 2))))) + ((q11EdgeEndpoint0082P06LogUp - q11EdgeEndpoint0082P06LogDown) / q11EdgeEndpoint0082P06LogDown)) = N3.frac (-7974077943213043367755677327307260137351330130821952580869821750254246033587354216387573223652462254862148903190971812303618044689341627563865787182225632657661) (719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpoint0082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (68629995018219745301334541852894590595525791564450181361178675804510134173817385338310296996551569645146383180407934993878277910170348919959318067839762432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7974077943213043367755677327307260137351330130821952580869821750254246033587354216387573223652462254862148903190971812303618044689341627563865787182225632657661 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320) * (68629995018219745301334541852894590595525791564450181361178675804510134173817385338310296996551569645146383180407934993878277910170348919959318067839762432000000000000000000000 : Int) = (46810220215575723357725838662360061659939438585616474303845803683492440220721295591127200202072673226663331900586404557247631110116201919743943319811359385717031321869647106451 : Int) * 719637656562247876490921685579407982282940524154849133709792911603900184514447386485040579834560586922290138897794308441409091379347837890952619023031467318968320 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P06LogY) * q11EdgeEndpoint0082P06LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P06LogY ^ 2))))) + ((q11EdgeEndpoint0082P06LogUp - q11EdgeEndpoint0082P06LogDown) / q11EdgeEndpoint0082P06LogDown)) + ((q11EdgeEndpoint0082P06LogK : Rat) * L2.hi)) = N3.frac (46810220215575723357725838662360061659939438585616474303845803683492440220721295591127200202072673226663331900586404557247631110116201919743943319811359385717031321869647106451) (68629995018219745301334541852894590595525791564450181361178675804510134173817385338310296996551569645146383180407934993878277910170348919959318067839762432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (68629995018219745301334541852894590595525791564450181361178675804510134173817385338310296996551569645146383180407934993878277910170348919959318067839762432000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (749940043155 : Int) * 68629995018219745301334541852894590595525791564450181361178675804510134173817385338310296996551569645146383180407934993878277910170348919959318067839762432000000000000000000000 ≤ (46810220215512609253674285328583057246791352725272387751073659648832030670922432751007499956366783883698144858465087767731921605038431755628637149761876352322120259722217500269 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (46810220215512609253674285328583057246791352725272387751073659648832030670922432751007499956366783883698144858465087767731921605038431755628637149761876352322120259722217500269 : Int) * 1099511627776 < ((749940043155 : Int)+1) * 68629995018219745301334541852894590595525791564450181361178675804510134173817385338310296996551569645146383180407934993878277910170348919959318067839762432000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P06LogY) * q11EdgeEndpoint0082P06LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P06LogY ^ 2))))) + ((q11EdgeEndpoint0082P06LogK : Rat) * L2.lo))) = N3.frac (749940043155) 1099511627776 := root129_rdn_cert (749940043155 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (68629995018219745301334541852894590595525791564450181361178675804510134173817385338310296996551569645146383180407934993878277910170348919959318067839762432000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((749940043157 : Int)-1) * 68629995018219745301334541852894590595525791564450181361178675804510134173817385338310296996551569645146383180407934993878277910170348919959318067839762432000000000000000000000 < (46810220215575723357725838662360061659939438585616474303845803683492440220721295591127200202072673226663331900586404557247631110116201919743943319811359385717031321869647106451 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (46810220215575723357725838662360061659939438585616474303845803683492440220721295591127200202072673226663331900586404557247631110116201919743943319811359385717031321869647106451 : Int) * 1099511627776 ≤ (749940043157 : Int) * 68629995018219745301334541852894590595525791564450181361178675804510134173817385338310296996551569645146383180407934993878277910170348919959318067839762432000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P06LogY) * q11EdgeEndpoint0082P06LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P06LogY ^ 2))))) + ((q11EdgeEndpoint0082P06LogUp - q11EdgeEndpoint0082P06LogDown) / q11EdgeEndpoint0082P06LogDown)) + ((q11EdgeEndpoint0082P06LogK : Rat) * L2.hi))) = N3.frac (749940043157) 1099511627776 := root129_rup_cert (749940043157 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpoint0082P06LogPositive.lo = N3.frac (749940043155) (1099511627776) := by simp only [q11EdgeEndpoint0082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpoint0082P06LogPositive.hi = N3.frac (749940043157) (1099511627776) := by simp only [q11EdgeEndpoint0082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (749940043155 : Int) * 1099511627776 = (749940043155 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P06LogY) * q11EdgeEndpoint0082P06LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P06LogY ^ 2))))) + ((q11EdgeEndpoint0082P06LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (749940043157 : Int) * 1099511627776 = (749940043157 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P06LogY * q11EdgeEndpoint0082P06LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P06LogY) * q11EdgeEndpoint0082P06LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P06LogY ^ 2))))) + ((q11EdgeEndpoint0082P06LogUp - q11EdgeEndpoint0082P06LogDown) / q11EdgeEndpoint0082P06LogDown)) + ((q11EdgeEndpoint0082P06LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpoint0082P06LogValue : QI := ⟨((749940043155 : Rat) / 1099511627776), ((749940043157 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpoint0082P06LogValue_exact : logI q11EdgeEndpoint0082P06LogArgument = q11EdgeEndpoint0082P06LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082P06LogArgument q11EdgeEndpoint0082P06LogK q11EdgeEndpoint0082P06LogPositive q11EdgeEndpoint0082P06LogValue q11EdgeEndpoint0082P06LogK_exact q11EdgeEndpoint0082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P06LogArgument = N3.frac (772641) (390625) := by simp only [q11EdgeEndpoint0082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (390625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 390625 < (772641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P06LogPositive.lo = N3.frac (749940043155) (1099511627776) := by simp only [q11EdgeEndpoint0082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P06LogPositive.hi = N3.frac (749940043157) (1099511627776) := by simp only [q11EdgeEndpoint0082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P06LogValue.lo = N3.frac (749940043155) (1099511627776) := by simp only [q11EdgeEndpoint0082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P06LogValue.hi = N3.frac (749940043157) (1099511627776) := by simp only [q11EdgeEndpoint0082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (749940043155 : Int) * 1099511627776 = (749940043155 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P06LogPositive.lo = q11EdgeEndpoint0082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (749940043157 : Int) * 1099511627776 = (749940043157 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P06LogPositive.hi = q11EdgeEndpoint0082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082P06AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082P06AtanArgument = q11EdgeEndpoint0082P06AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P06AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P06AtanArgument = q11EdgeEndpoint0082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P06AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082P06AtanMagnitude = q11EdgeEndpoint0082P06AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P06AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P06AtanMagnitude = q11EdgeEndpoint0082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P06AtanIndex_exact : atIdx q11EdgeEndpoint0082P06AtanReduced = q11EdgeEndpoint0082P06AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082P06AtanIndex]
theorem q11EdgeEndpoint0082P06AtanRatio_exact : (q11EdgeEndpoint0082P06AtanReduced - (q11EdgeEndpoint0082P06AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082P06AtanReduced * ((q11EdgeEndpoint0082P06AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082P06AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P06AtanReduced - ((q11EdgeEndpoint0082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P06AtanReduced * ((q11EdgeEndpoint0082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082P06AtanReduced * ((q11EdgeEndpoint0082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P06AtanReduced - ((q11EdgeEndpoint0082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P06AtanReduced * ((q11EdgeEndpoint0082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082P06AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P06AtanReduced - ((q11EdgeEndpoint0082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P06AtanReduced * ((q11EdgeEndpoint0082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082P06AtanDown_exact : rdn q11EdgeEndpoint0082P06AtanRatio = q11EdgeEndpoint0082P06AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082P06AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082P06AtanRatio) = q11EdgeEndpoint0082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082P06AtanUp_exact : rup q11EdgeEndpoint0082P06AtanRatio = q11EdgeEndpoint0082P06AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082P06AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P06AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082P06AtanRatio) = q11EdgeEndpoint0082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082P06AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082P06AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082P06AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082P06AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P06AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P06AtanH6_exact : hsum (-q11EdgeEndpoint0082P06AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082P06AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082P06AtanH5_exact : hsum (-q11EdgeEndpoint0082P06AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082P06AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH6)) = q11EdgeEndpoint0082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P06AtanDown ^ 2) 5 0 q11EdgeEndpoint0082P06AtanH6 q11EdgeEndpoint0082P06AtanH5 q11EdgeEndpoint0082P06AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082P06AtanH4_exact : hsum (-q11EdgeEndpoint0082P06AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082P06AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P06AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH5)) = q11EdgeEndpoint0082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P06AtanDown ^ 2) 4 1 q11EdgeEndpoint0082P06AtanH5 q11EdgeEndpoint0082P06AtanH4 q11EdgeEndpoint0082P06AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082P06AtanH3_exact : hsum (-q11EdgeEndpoint0082P06AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082P06AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P06AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P06AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH4)) = q11EdgeEndpoint0082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P06AtanDown ^ 2) 3 2 q11EdgeEndpoint0082P06AtanH4 q11EdgeEndpoint0082P06AtanH3 q11EdgeEndpoint0082P06AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082P06AtanH2_exact : hsum (-q11EdgeEndpoint0082P06AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082P06AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P06AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P06AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH3)) = q11EdgeEndpoint0082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P06AtanDown ^ 2) 2 3 q11EdgeEndpoint0082P06AtanH3 q11EdgeEndpoint0082P06AtanH2 q11EdgeEndpoint0082P06AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082P06AtanH1_exact : hsum (-q11EdgeEndpoint0082P06AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082P06AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P06AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P06AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH2)) = q11EdgeEndpoint0082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P06AtanDown ^ 2) 1 4 q11EdgeEndpoint0082P06AtanH2 q11EdgeEndpoint0082P06AtanH1 q11EdgeEndpoint0082P06AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082P06AtanH0_exact : hsum (-q11EdgeEndpoint0082P06AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082P06AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P06AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P06AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P06AtanDown ^ 2)) * q11EdgeEndpoint0082P06AtanH1)) = q11EdgeEndpoint0082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P06AtanDown ^ 2) 0 5 q11EdgeEndpoint0082P06AtanH1 q11EdgeEndpoint0082P06AtanH0 q11EdgeEndpoint0082P06AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082P06AtanP0_exact : (q11EdgeEndpoint0082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P06AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P06AtanP1_exact : (q11EdgeEndpoint0082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P06AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06AtanP0 * (q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P06AtanP0 * (q11EdgeEndpoint0082P06AtanDown ^ 2)) = q11EdgeEndpoint0082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P06AtanDown ^ 2) 0 q11EdgeEndpoint0082P06AtanP0 q11EdgeEndpoint0082P06AtanP1 q11EdgeEndpoint0082P06AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082P06AtanP2_exact : (q11EdgeEndpoint0082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P06AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P06AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06AtanP1 * (q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P06AtanP1 * (q11EdgeEndpoint0082P06AtanDown ^ 2)) = q11EdgeEndpoint0082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P06AtanDown ^ 2) 1 q11EdgeEndpoint0082P06AtanP1 q11EdgeEndpoint0082P06AtanP2 q11EdgeEndpoint0082P06AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082P06AtanP3_exact : (q11EdgeEndpoint0082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P06AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P06AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06AtanP2 * (q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P06AtanP2 * (q11EdgeEndpoint0082P06AtanDown ^ 2)) = q11EdgeEndpoint0082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P06AtanDown ^ 2) 2 q11EdgeEndpoint0082P06AtanP2 q11EdgeEndpoint0082P06AtanP3 q11EdgeEndpoint0082P06AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082P06AtanP4_exact : (q11EdgeEndpoint0082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P06AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P06AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06AtanP3 * (q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P06AtanP3 * (q11EdgeEndpoint0082P06AtanDown ^ 2)) = q11EdgeEndpoint0082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P06AtanDown ^ 2) 3 q11EdgeEndpoint0082P06AtanP3 q11EdgeEndpoint0082P06AtanP4 q11EdgeEndpoint0082P06AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082P06AtanP5_exact : (q11EdgeEndpoint0082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P06AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P06AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06AtanP4 * (q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P06AtanP4 * (q11EdgeEndpoint0082P06AtanDown ^ 2)) = q11EdgeEndpoint0082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P06AtanDown ^ 2) 4 q11EdgeEndpoint0082P06AtanP4 q11EdgeEndpoint0082P06AtanP5 q11EdgeEndpoint0082P06AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082P06AtanP6_exact : (q11EdgeEndpoint0082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P06AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082P06AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P06AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanDown) := pow_two q11EdgeEndpoint0082P06AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P06AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P06AtanP5 * (q11EdgeEndpoint0082P06AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P06AtanP5 * (q11EdgeEndpoint0082P06AtanDown ^ 2)) = q11EdgeEndpoint0082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P06AtanDown ^ 2) 5 q11EdgeEndpoint0082P06AtanP5 q11EdgeEndpoint0082P06AtanP6 q11EdgeEndpoint0082P06AtanP5_exact hBridge19
def q11EdgeEndpoint0082P06AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P06AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P06AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P06AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082P06AtanSeries_exact : atser q11EdgeEndpoint0082P06AtanRatio = q11EdgeEndpoint0082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082P06AtanRatio q11EdgeEndpoint0082P06AtanDown q11EdgeEndpoint0082P06AtanUp q11EdgeEndpoint0082P06AtanH0 q11EdgeEndpoint0082P06AtanP6 q11EdgeEndpoint0082P06AtanSeries
    q11EdgeEndpoint0082P06AtanDown_exact q11EdgeEndpoint0082P06AtanUp_exact q11EdgeEndpoint0082P06AtanH0_exact q11EdgeEndpoint0082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P06AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P06AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P06AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P06AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanH0) - ((q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanH0) + ((q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082P06AtanUp - q11EdgeEndpoint0082P06AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanH0) + ((q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P06AtanUp - q11EdgeEndpoint0082P06AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082P06AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082P06AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanH0) - ((q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanH0) + ((q11EdgeEndpoint0082P06AtanDown * q11EdgeEndpoint0082P06AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P06AtanUp - q11EdgeEndpoint0082P06AtanDown)) = q11EdgeEndpoint0082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082P06AtanShifted_exact : atanS q11EdgeEndpoint0082P06AtanReduced = q11EdgeEndpoint0082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082P06AtanReduced q11EdgeEndpoint0082P06AtanRatio q11EdgeEndpoint0082P06AtanIndex q11EdgeEndpoint0082P06AtanSeries q11EdgeEndpoint0082P06AtanShifted
    q11EdgeEndpoint0082P06AtanIndex_exact q11EdgeEndpoint0082P06AtanRatio_exact q11EdgeEndpoint0082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P06AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P06AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082P06AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082P06AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082P06AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082P06AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082P06AtanSeries.lo) = q11EdgeEndpoint0082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082P06AtanSeries.hi) = q11EdgeEndpoint0082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082P06AtanPositive_exact : atanP q11EdgeEndpoint0082P06AtanMagnitude = q11EdgeEndpoint0082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082P06AtanMagnitude q11EdgeEndpoint0082P06AtanReduced q11EdgeEndpoint0082P06AtanShifted q11EdgeEndpoint0082P06AtanPositive
    q11EdgeEndpoint0082P06AtanReduced_exact q11EdgeEndpoint0082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P06AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P06AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P06AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P06AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P06AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P06AtanShifted.lo = q11EdgeEndpoint0082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P06AtanShifted.hi = q11EdgeEndpoint0082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082P06AtanValue_exact : atanI q11EdgeEndpoint0082P06AtanArgument = q11EdgeEndpoint0082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082P06AtanArgument q11EdgeEndpoint0082P06AtanMagnitude q11EdgeEndpoint0082P06AtanPositive q11EdgeEndpoint0082P06AtanValue
    q11EdgeEndpoint0082P06AtanMagnitude_exact q11EdgeEndpoint0082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P06AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P06AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P06AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082P06AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082P06AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082P06AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082P06AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082P06AtanPositive.lo) = q11EdgeEndpoint0082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082P06AtanPositive.hi) = q11EdgeEndpoint0082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082P06 : EV := ⟨⟨((-509497657479 : Rat) / 549755813888), ((-254748828739 : Rat) / 274877906944)⟩, ⟨((749940043155 : Rat) / 2199023255552), ((749940043157 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082P06AtU_exact : edge q11EdgeEndpoint0082P06U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P06 := by
  refine q11Edge082_exact q11EdgeEndpoint0082P06U q11EdgeEndpoint0082Y q11EdgeEndpoint0082P06LogArgument q11EdgeEndpoint0082P06AtanArgument q11EdgeEndpoint0082P06LogValue q11EdgeEndpoint0082P06AtanValue q11EdgeEndpoint0082P06
    q11EdgeEndpoint0082P06LogArgument_exact q11EdgeEndpoint0082P06AtanArgument_exact q11EdgeEndpoint0082P06LogValue_exact q11EdgeEndpoint0082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P06U = N3.frac (879) (625) := by simp only [q11EdgeEndpoint0082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 625 ≤ (879 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082P06LogValue.lo = N3.frac (749940043155) (1099511627776) := by simp only [q11EdgeEndpoint0082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082P06LogValue.hi = N3.frac (749940043157) (1099511627776) := by simp only [q11EdgeEndpoint0082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (749940043155 : Int) * (2199023255552 : Int) = (749940043155 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.lo) = N3.frac (749940043155) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (749940043157 : Int) * (2199023255552 : Int) = (749940043157 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.hi) = N3.frac (749940043157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082P06AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082P06AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((749940043155 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449083212397 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449083212397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (879 : Int) * (-1449083212397 : Int) * (1374389534720000 : Int) = (-1273744143696963 : Int) * 625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1273744143696963) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P06AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1273744143696963 : Int) * 1 + (0 : Int) * 1374389534720000) * (1374389534720000 : Int) = (-1273744143696963 : Int) * 1374389534720000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P06AtanValue.lo)) = N3.frac (-1273744143696963) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((749940043157 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449083212395 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449083212395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (274877906944000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (879 : Int) * (-1449083212395 : Int) * (274877906944000 : Int) = (-254748828739041 : Int) * 625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.hi) - (1 : Rat))) = N3.frac (-254748828739041) (274877906944000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P06AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (274877906944000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (274877906944000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-254748828739041 : Int) * 1 + (0 : Int) * 274877906944000) * (274877906944000 : Int) = (-254748828739041 : Int) * 274877906944000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P06AtanValue.hi)) = N3.frac (-254748828739041) (274877906944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374389534720000 : Nat) := by decide +kernel
  have hInt79 : (-1018995314958 : Int) * 1374389534720000 ≤ (-1273744143696963 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1273744143696963 : Int) * 1099511627776 < ((-1018995314958 : Int)+1) * 1374389534720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P06AtanValue.lo))) = N3.frac (-1018995314958) 1099511627776 := root129_rdn_cert (-1018995314958 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (274877906944000 : Nat) := by decide +kernel
  have hInt83 : ((-1018995314956 : Int)-1) * 274877906944000 < (-254748828739041 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-254748828739041 : Int) * 1099511627776 ≤ (-1018995314956 : Int) * 274877906944000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P06AtanValue.hi))) = N3.frac (-1018995314956) 1099511627776 := root129_rup_cert (-1018995314956 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082P06.g.lo = N3.frac (-509497657479) (549755813888) := by simp only [q11EdgeEndpoint0082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-1018995314958 : Int) * 549755813888 = (-509497657479 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P06AtanValue.lo))) = q11EdgeEndpoint0082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082P06.g.hi = N3.frac (-254748828739) (274877906944) := by simp only [q11EdgeEndpoint0082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-1018995314956 : Int) * 274877906944 = (-254748828739 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P06AtanValue.hi))) = q11EdgeEndpoint0082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082P06.l.lo = N3.frac (749940043155) (2199023255552) := by simp only [q11EdgeEndpoint0082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (749940043155 : Int) * 2199023255552 = (749940043155 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.lo) = q11EdgeEndpoint0082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082P06.l.hi = N3.frac (749940043157) (2199023255552) := by simp only [q11EdgeEndpoint0082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (749940043157 : Int) * 2199023255552 = (749940043157 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P06LogValue.hi) = q11EdgeEndpoint0082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082P06.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082P06AtanValue.lo = q11EdgeEndpoint0082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082P06.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082P06AtanValue.hi = q11EdgeEndpoint0082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082P06_exact : edge (q11EdgeEndpoint0082X - pinnedEdge 6) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P06 := by
  rw [q11EdgeEndpoint0082P06U_exact]
  exact q11EdgeEndpoint0082P06AtU_exact

end Li2Lean.P0.Q11Data
end
