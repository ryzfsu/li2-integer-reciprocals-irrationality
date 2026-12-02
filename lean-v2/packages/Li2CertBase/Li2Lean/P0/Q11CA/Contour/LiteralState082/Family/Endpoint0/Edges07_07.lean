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

def q11EdgeEndpoint0082P07U : Rat := ((6407 : Rat) / 5000)
def q11EdgeEndpoint0082P07LogArgument : Rat := ((41049649 : Rat) / 25000000)
def q11EdgeEndpoint0082P07AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P07U_exact : q11EdgeEndpoint0082X - pinnedEdge 7 = q11EdgeEndpoint0082P07U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 32 - (36 : Int) * 625) * (5000 : Int) = (6407 : Int) * 625 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X - pinnedEdge 7) = N3.frac (6407) (5000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082P07U = N3.frac (6407) (5000) := by simp only [q11EdgeEndpoint0082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6407 : Int) * 5000 = (6407 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X - pinnedEdge 7) = q11EdgeEndpoint0082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082P07LogArgument_exact : q11EdgeEndpoint0082P07U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082P07LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082P07U = N3.frac (6407) (5000) := by simp only [q11EdgeEndpoint0082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6407 : Int) * (6407 : Int) * (25000000 : Int) = (41049649 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07U * q11EdgeEndpoint0082P07U) = N3.frac (41049649) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07U ^ 2) = (q11EdgeEndpoint0082P07U * q11EdgeEndpoint0082P07U) := pow_two q11EdgeEndpoint0082P07U
  have hBridge8 : (q11EdgeEndpoint0082P07U ^ 2) = N3.frac (41049649) (25000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpoint0082Y ^ 2) = (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) := pow_two q11EdgeEndpoint0082Y
  have hBridge16 : (q11EdgeEndpoint0082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((41049649 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (41049649 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082P07U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (41049649) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082P07LogArgument = N3.frac (41049649) (25000000) := by simp only [q11EdgeEndpoint0082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41049649 : Int) * 25000000 = (41049649 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082P07U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082P07AtanArgument_exact : q11EdgeEndpoint0082P07U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P07AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082P07U = N3.frac (6407) (5000) := by simp only [q11EdgeEndpoint0082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082P07U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082P07U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082P07AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082P07U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082P07AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082P07LogK : Int := 1
def q11EdgeEndpoint0082P07LogDown : Rat := ((112836415979 : Rat) / 137438953472)
def q11EdgeEndpoint0082P07LogUp : Rat := ((902691327833 : Rat) / 1099511627776)
def q11EdgeEndpoint0082P07LogY : Rat := ((-24602537493 : Rat) / 250275369451)
theorem q11EdgeEndpoint0082P07LogK_exact : logRed q11EdgeEndpoint0082P07LogArgument = q11EdgeEndpoint0082P07LogK := by
  have hBridge1 : q11EdgeEndpoint0082P07LogArgument = N3.frac (41049649) (25000000) := by simp only [q11EdgeEndpoint0082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-7047151 : Int) * 41049649 + (11571323 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082P07LogArgument.num = (41049649 : Int) ∧ q11EdgeEndpoint0082P07LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (-7047151) (11571323) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 25 ≤ 41049649 := by decide +kernel
  have hInt6 : (41049649 : Nat) < 2 ^ (25 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 41049649 = 25 := N3.log2 hInt5 hInt6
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
  have hInt21 : (41049649 : Int) * 1 * (50000000 : Int) = (41049649 : Int) * 25000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P07LogArgument / pow2z (1 : Int)) = N3.frac (41049649) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (41049649 : Int) * 3 ≤ (4 : Int) * 50000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (50000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 50000000 ≤ (41049649 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (25 : Int) - 24 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41049649 : Int) - (Nat.log2 25000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082P07LogDown_exact : rdn (q11EdgeEndpoint0082P07LogArgument / pow2z q11EdgeEndpoint0082P07LogK) = q11EdgeEndpoint0082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpoint0082P07LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P07LogArgument = N3.frac (41049649) (25000000) := by simp only [q11EdgeEndpoint0082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41049649 : Int) * 1 * (50000000 : Int) = (41049649 : Int) * 25000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07LogArgument / pow2z q11EdgeEndpoint0082P07LogK) = N3.frac (41049649) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000000 : Nat) := by decide +kernel
  have hInt17 : (902691327832 : Int) * 50000000 ≤ (41049649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (41049649 : Int) * 1099511627776 < ((902691327832 : Int)+1) * 50000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082P07LogArgument / pow2z q11EdgeEndpoint0082P07LogK)) = N3.frac (902691327832) 1099511627776 := root129_rdn_cert (902691327832 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P07LogDown = N3.frac (112836415979) (137438953472) := by simp only [q11EdgeEndpoint0082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (902691327832 : Int) * 137438953472 = (112836415979 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082P07LogArgument / pow2z q11EdgeEndpoint0082P07LogK)) = q11EdgeEndpoint0082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P07LogUp_exact : rup (q11EdgeEndpoint0082P07LogArgument / pow2z q11EdgeEndpoint0082P07LogK) = q11EdgeEndpoint0082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpoint0082P07LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P07LogArgument = N3.frac (41049649) (25000000) := by simp only [q11EdgeEndpoint0082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41049649 : Int) * 1 * (50000000 : Int) = (41049649 : Int) * 25000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07LogArgument / pow2z q11EdgeEndpoint0082P07LogK) = N3.frac (41049649) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000000 : Nat) := by decide +kernel
  have hInt17 : ((902691327833 : Int)-1) * 50000000 < (41049649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (41049649 : Int) * 1099511627776 ≤ (902691327833 : Int) * 50000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082P07LogArgument / pow2z q11EdgeEndpoint0082P07LogK)) = N3.frac (902691327833) 1099511627776 := root129_rup_cert (902691327833 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P07LogUp = N3.frac (902691327833) (1099511627776) := by simp only [q11EdgeEndpoint0082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (902691327833 : Int) * 1099511627776 = (902691327833 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082P07LogArgument / pow2z q11EdgeEndpoint0082P07LogK)) = q11EdgeEndpoint0082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P07LogY_exact : logCoordinate q11EdgeEndpoint0082P07LogDown = q11EdgeEndpoint0082P07LogY := by
  have hBridge1 : q11EdgeEndpoint0082P07LogDown = N3.frac (112836415979) (137438953472) := by simp only [q11EdgeEndpoint0082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((112836415979 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-24602537493 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082P07LogDown - (1 : Rat)) = N3.frac (-24602537493) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((112836415979 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (250275369451 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082P07LogDown + (1 : Rat)) = N3.frac (250275369451) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-24602537493 : Int) * 137438953472 * (250275369451 : Int) = (-24602537493 : Int) * 137438953472 * (250275369451 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082P07LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P07LogDown + (1 : Rat))) = N3.frac (-24602537493) (250275369451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082P07LogDown = ((q11EdgeEndpoint0082P07LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082P07LogDown = N3.frac (-24602537493) (250275369451) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-24602537493 : Int) * 250275369451 = (-24602537493 : Int) * 250275369451 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082P07LogDown = q11EdgeEndpoint0082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082P07LogH0 : Rat := ((372431694965801254518257935834881174449691434945357033241520133001838117466721692781350111111492074872937661294325292 : Rat) / 371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385)
def q11EdgeEndpoint0082P07LogH1 : Rat := ((5961201162074742504289528332359093873342909075247918599310316094509385851092271094267463721729 : Rat) / 17779800080536176524196256495851769505102431299609691274751342788888872837350090613196494069155)
def q11EdgeEndpoint0082P07LogH2 : Rat := ((19055014712926683610983128427528615412918430695989632153300351257869152 : Rat) / 94617048477519028021471392639274780438607140351578818722407782431617385)
def q11EdgeEndpoint0082P07LogH3 : Rat := ((43485316767770075801439979734176661883211396615 : Rat) / 302108656634362332022122776234123881378157295677)
def q11EdgeEndpoint0082P07LogH4 : Rat := ((694462929752030220980852 : Rat) / 6201138294829619860098699)
def q11EdgeEndpoint0082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P07LogP1 : Rat := ((605284851094470725049 : Rat) / 62637760553834544041401)
def q11EdgeEndpoint0082P07LogP2 : Rat := ((366369750964455598479216583289283756052401 : Rat) / 3923489047199510805482113977066543914002042801)
def q11EdgeEndpoint0082P07LogP3 : Rat := ((221758060158038829231242123628882020559741021223419364507292649 : Rat) / 245758567474075397458367253608505923217161403510594334343916318004201)
def q11EdgeEndpoint0082P07LogP4 : Rat := ((134226794421757213932036521069001971813172760109364086850955443847351052199057864801 : Rat) / 15393766303494525129174248048356510394028079047281117986797699384319370421948130401035925601)
def q11EdgeEndpoint0082P07LogP5 : Rat := ((81245445274461448983054322482614913582178654776056276830959794855914316353652822015729472013456286100249 : Rat) / 964231047739976768130958797577161091775997175582432690158766383251931912376096544725728706322637289581049299807001)
def q11EdgeEndpoint0082P07LogP6 : Rat := ((49176637245056368374959360997223783617452975895074557250987754813400895273494137631269073119424471030951756260256303729437201 : Rat) / 60397273486909669883395039288412874064328028101603871306921773041264493939880999948236079984180173293925900912458871383834708903853648401)
theorem q11EdgeEndpoint0082P07LogH6_exact : hsum (q11EdgeEndpoint0082P07LogY ^ 2) 6 0 = q11EdgeEndpoint0082P07LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge8 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082P07LogH5_exact : hsum (q11EdgeEndpoint0082P07LogY ^ 2) 5 1 = q11EdgeEndpoint0082P07LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge8 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (605284851094470725049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 62637760553834544041401 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH6)) = q11EdgeEndpoint0082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P07LogY ^ 2) 5 0 q11EdgeEndpoint0082P07LogH6 q11EdgeEndpoint0082P07LogH5 q11EdgeEndpoint0082P07LogH6_exact hBridge32
theorem q11EdgeEndpoint0082P07LogH4_exact : hsum (q11EdgeEndpoint0082P07LogY ^ 2) 4 2 = q11EdgeEndpoint0082P07LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge8 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P07LogH4 = N3.frac (694462929752030220980852) (6201138294829619860098699) := by simp only [q11EdgeEndpoint0082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (689015366092179984455411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (605284851094470725049 : Int) * (1 : Int) * (689015366092179984455411 : Int) = (605284851094470725049 : Int) * 62637760553834544041401 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH5) = N3.frac (605284851094470725049) (689015366092179984455411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (689015366092179984455411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6201138294829619860098699 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 689015366092179984455411 + (605284851094470725049 : Int) * 9) * (6201138294829619860098699 : Int) = (694462929752030220980852 : Int) * 9 * 689015366092179984455411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH5)) = N3.frac (694462929752030220980852) (6201138294829619860098699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6201138294829619860098699 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6201138294829619860098699 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (694462929752030220980852 : Int) * 6201138294829619860098699 = (694462929752030220980852 : Int) * 6201138294829619860098699 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH5)) = q11EdgeEndpoint0082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P07LogY ^ 2) 4 1 q11EdgeEndpoint0082P07LogH5 q11EdgeEndpoint0082P07LogH4 q11EdgeEndpoint0082P07LogH5_exact hBridge32
theorem q11EdgeEndpoint0082P07LogH3_exact : hsum (q11EdgeEndpoint0082P07LogY ^ 2) 3 3 = q11EdgeEndpoint0082P07LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge8 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P07LogH3 = N3.frac (43485316767770075801439979734176661883211396615) (302108656634362332022122776234123881378157295677) := by simp only [q11EdgeEndpoint0082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P07LogH4 = N3.frac (694462929752030220980852) (6201138294829619860098699) := by simp only [q11EdgeEndpoint0082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6201138294829619860098699 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43158379519194618860303253747731983054022470811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (605284851094470725049 : Int) * (694462929752030220980852 : Int) * (43158379519194618860303253747731983054022470811 : Int) = (46705321225065277305246569492096975598417972 : Int) * 62637760553834544041401 * 6201138294829619860098699 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH4) = N3.frac (46705321225065277305246569492096975598417972) (43158379519194618860303253747731983054022470811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43158379519194618860303253747731983054022470811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (302108656634362332022122776234123881378157295677 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43158379519194618860303253747731983054022470811 + (46705321225065277305246569492096975598417972 : Int) * 7) * (302108656634362332022122776234123881378157295677 : Int) = (43485316767770075801439979734176661883211396615 : Int) * 7 * 43158379519194618860303253747731983054022470811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH4)) = N3.frac (43485316767770075801439979734176661883211396615) (302108656634362332022122776234123881378157295677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (302108656634362332022122776234123881378157295677 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (302108656634362332022122776234123881378157295677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43485316767770075801439979734176661883211396615 : Int) * 302108656634362332022122776234123881378157295677 = (43485316767770075801439979734176661883211396615 : Int) * 302108656634362332022122776234123881378157295677 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH4)) = q11EdgeEndpoint0082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P07LogY ^ 2) 3 2 q11EdgeEndpoint0082P07LogH4 q11EdgeEndpoint0082P07LogH3 q11EdgeEndpoint0082P07LogH4_exact hBridge32
theorem q11EdgeEndpoint0082P07LogH2_exact : hsum (q11EdgeEndpoint0082P07LogY ^ 2) 2 4 = q11EdgeEndpoint0082P07LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge8 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P07LogH2 = N3.frac (19055014712926683610983128427528615412918430695989632153300351257869152) (94617048477519028021471392639274780438607140351578818722407782431617385) := by simp only [q11EdgeEndpoint0082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P07LogH3 = N3.frac (43485316767770075801439979734176661883211396615) (302108656634362332022122776234123881378157295677) := by simp only [q11EdgeEndpoint0082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (302108656634362332022122776234123881378157295677 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18923409695503805604294278527854956087721428070315763744481556486323477 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (605284851094470725049 : Int) * (43485316767770075801439979734176661883211396615 : Int) * (18923409695503805604294278527854956087721428070315763744481556486323477 : Int) = (26321003484575601337769979934731865039400525134773681763758954309135 : Int) * 62637760553834544041401 * 302108656634362332022122776234123881378157295677 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH3) = N3.frac (26321003484575601337769979934731865039400525134773681763758954309135) (18923409695503805604294278527854956087721428070315763744481556486323477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18923409695503805604294278527854956087721428070315763744481556486323477 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (94617048477519028021471392639274780438607140351578818722407782431617385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18923409695503805604294278527854956087721428070315763744481556486323477 + (26321003484575601337769979934731865039400525134773681763758954309135 : Int) * 5) * (94617048477519028021471392639274780438607140351578818722407782431617385 : Int) = (19055014712926683610983128427528615412918430695989632153300351257869152 : Int) * 5 * 18923409695503805604294278527854956087721428070315763744481556486323477 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH3)) = N3.frac (19055014712926683610983128427528615412918430695989632153300351257869152) (94617048477519028021471392639274780438607140351578818722407782431617385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94617048477519028021471392639274780438607140351578818722407782431617385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (94617048477519028021471392639274780438607140351578818722407782431617385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19055014712926683610983128427528615412918430695989632153300351257869152 : Int) * 94617048477519028021471392639274780438607140351578818722407782431617385 = (19055014712926683610983128427528615412918430695989632153300351257869152 : Int) * 94617048477519028021471392639274780438607140351578818722407782431617385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH3)) = q11EdgeEndpoint0082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P07LogY ^ 2) 2 3 q11EdgeEndpoint0082P07LogH3 q11EdgeEndpoint0082P07LogH2 q11EdgeEndpoint0082P07LogH3_exact hBridge32
theorem q11EdgeEndpoint0082P07LogH1_exact : hsum (q11EdgeEndpoint0082P07LogY ^ 2) 1 5 = q11EdgeEndpoint0082P07LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge8 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P07LogH1 = N3.frac (5961201162074742504289528332359093873342909075247918599310316094509385851092271094267463721729) (17779800080536176524196256495851769505102431299609691274751342788888872837350090613196494069155) := by simp only [q11EdgeEndpoint0082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P07LogH2 = N3.frac (19055014712926683610983128427528615412918430695989632153300351257869152) (94617048477519028021471392639274780438607140351578818722407782431617385) := by simp only [q11EdgeEndpoint0082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (94617048477519028021471392639274780438607140351578818722407782431617385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5926600026845392174732085498617256501700810433203230424917114262962957612450030204398831356385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (605284851094470725049 : Int) * (19055014712926683610983128427528615412918430695989632153300351257869152 : Int) * (5926600026845392174732085498617256501700810433203230424917114262962957612450030204398831356385 : Int) = (11533711743116776519147611247279123880699547348229391464400610515476079547413629956210788448 : Int) * 62637760553834544041401 * 94617048477519028021471392639274780438607140351578818722407782431617385 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH2) = N3.frac (11533711743116776519147611247279123880699547348229391464400610515476079547413629956210788448) (5926600026845392174732085498617256501700810433203230424917114262962957612450030204398831356385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5926600026845392174732085498617256501700810433203230424917114262962957612450030204398831356385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17779800080536176524196256495851769505102431299609691274751342788888872837350090613196494069155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5926600026845392174732085498617256501700810433203230424917114262962957612450030204398831356385 + (11533711743116776519147611247279123880699547348229391464400610515476079547413629956210788448 : Int) * 3) * (17779800080536176524196256495851769505102431299609691274751342788888872837350090613196494069155 : Int) = (5961201162074742504289528332359093873342909075247918599310316094509385851092271094267463721729 : Int) * 3 * 5926600026845392174732085498617256501700810433203230424917114262962957612450030204398831356385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH2)) = N3.frac (5961201162074742504289528332359093873342909075247918599310316094509385851092271094267463721729) (17779800080536176524196256495851769505102431299609691274751342788888872837350090613196494069155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17779800080536176524196256495851769505102431299609691274751342788888872837350090613196494069155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17779800080536176524196256495851769505102431299609691274751342788888872837350090613196494069155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5961201162074742504289528332359093873342909075247918599310316094509385851092271094267463721729 : Int) * 17779800080536176524196256495851769505102431299609691274751342788888872837350090613196494069155 = (5961201162074742504289528332359093873342909075247918599310316094509385851092271094267463721729 : Int) * 17779800080536176524196256495851769505102431299609691274751342788888872837350090613196494069155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH2)) = q11EdgeEndpoint0082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P07LogY ^ 2) 1 4 q11EdgeEndpoint0082P07LogH2 q11EdgeEndpoint0082P07LogH1 q11EdgeEndpoint0082P07LogH2_exact hBridge32
theorem q11EdgeEndpoint0082P07LogH0_exact : hsum (q11EdgeEndpoint0082P07LogY ^ 2) 0 6 = q11EdgeEndpoint0082P07LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge8 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P07LogH0 = N3.frac (372431694965801254518257935834881174449691434945357033241520133001838117466721692781350111111492074872937661294325292) (371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385) := by simp only [q11EdgeEndpoint0082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P07LogH1 = N3.frac (5961201162074742504289528332359093873342909075247918599310316094509385851092271094267463721729) (17779800080536176524196256495851769505102431299609691274751342788888872837350090613196494069155) := by simp only [q11EdgeEndpoint0082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17779800080536176524196256495851769505102431299609691274751342788888872837350090613196494069155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (605284851094470725049 : Int) * (5961201162074742504289528332359093873342909075247918599310316094509385851092271094267463721729 : Int) * (371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 : Int) = (1202741585910198787838798767674154115932522346120447530395075449844331201924523061944559177276718384233680868629907 : Int) * 62637760553834544041401 * 17779800080536176524196256495851769505102431299609691274751342788888872837350090613196494069155 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH1) = N3.frac (1202741585910198787838798767674154115932522346120447530395075449844331201924523061944559177276718384233680868629907) (371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 + (1202741585910198787838798767674154115932522346120447530395075449844331201924523061944559177276718384233680868629907 : Int) * 1) * (371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 : Int) = (372431694965801254518257935834881174449691434945357033241520133001838117466721692781350111111492074872937661294325292 : Int) * 1 * 371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH1)) = N3.frac (372431694965801254518257935834881174449691434945357033241520133001838117466721692781350111111492074872937661294325292) (371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (372431694965801254518257935834881174449691434945357033241520133001838117466721692781350111111492074872937661294325292 : Int) * 371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 = (372431694965801254518257935834881174449691434945357033241520133001838117466721692781350111111492074872937661294325292 : Int) * 371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P07LogY ^ 2) * q11EdgeEndpoint0082P07LogH1)) = q11EdgeEndpoint0082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P07LogY ^ 2) 0 5 q11EdgeEndpoint0082P07LogH1 q11EdgeEndpoint0082P07LogH0 q11EdgeEndpoint0082P07LogH1_exact hBridge32
theorem q11EdgeEndpoint0082P07LogP0_exact : (q11EdgeEndpoint0082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P07LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P07LogP1_exact : (q11EdgeEndpoint0082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P07LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogP1 = N3.frac (605284851094470725049) (62637760553834544041401) := by simp only [q11EdgeEndpoint0082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge10 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (605284851094470725049 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 1 * 62637760553834544041401 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07LogP0 * (q11EdgeEndpoint0082P07LogY ^ 2)) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (605284851094470725049 : Int) * 62637760553834544041401 = (605284851094470725049 : Int) * 62637760553834544041401 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P07LogP0 * (q11EdgeEndpoint0082P07LogY ^ 2)) = q11EdgeEndpoint0082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P07LogY ^ 2) 0 q11EdgeEndpoint0082P07LogP0 q11EdgeEndpoint0082P07LogP1 q11EdgeEndpoint0082P07LogP0_exact hBridge19
theorem q11EdgeEndpoint0082P07LogP2_exact : (q11EdgeEndpoint0082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P07LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogP2 = N3.frac (366369750964455598479216583289283756052401) (3923489047199510805482113977066543914002042801) := by simp only [q11EdgeEndpoint0082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P07LogP1 = N3.frac (605284851094470725049) (62637760553834544041401) := by simp only [q11EdgeEndpoint0082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge10 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge9.trans hBridge8
  have hInt11 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3923489047199510805482113977066543914002042801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (605284851094470725049 : Int) * (605284851094470725049 : Int) * (3923489047199510805482113977066543914002042801 : Int) = (366369750964455598479216583289283756052401 : Int) * 62637760553834544041401 * 62637760553834544041401 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07LogP1 * (q11EdgeEndpoint0082P07LogY ^ 2)) = N3.frac (366369750964455598479216583289283756052401) (3923489047199510805482113977066543914002042801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3923489047199510805482113977066543914002042801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3923489047199510805482113977066543914002042801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (366369750964455598479216583289283756052401 : Int) * 3923489047199510805482113977066543914002042801 = (366369750964455598479216583289283756052401 : Int) * 3923489047199510805482113977066543914002042801 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P07LogP1 * (q11EdgeEndpoint0082P07LogY ^ 2)) = q11EdgeEndpoint0082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P07LogY ^ 2) 1 q11EdgeEndpoint0082P07LogP1 q11EdgeEndpoint0082P07LogP2 q11EdgeEndpoint0082P07LogP1_exact hBridge19
theorem q11EdgeEndpoint0082P07LogP3_exact : (q11EdgeEndpoint0082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P07LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogP3 = N3.frac (221758060158038829231242123628882020559741021223419364507292649) (245758567474075397458367253608505923217161403510594334343916318004201) := by simp only [q11EdgeEndpoint0082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P07LogP2 = N3.frac (366369750964455598479216583289283756052401) (3923489047199510805482113977066543914002042801) := by simp only [q11EdgeEndpoint0082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge10 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge9.trans hBridge8
  have hInt11 : (3923489047199510805482113977066543914002042801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (245758567474075397458367253608505923217161403510594334343916318004201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (366369750964455598479216583289283756052401 : Int) * (605284851094470725049 : Int) * (245758567474075397458367253608505923217161403510594334343916318004201 : Int) = (221758060158038829231242123628882020559741021223419364507292649 : Int) * 3923489047199510805482113977066543914002042801 * 62637760553834544041401 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07LogP2 * (q11EdgeEndpoint0082P07LogY ^ 2)) = N3.frac (221758060158038829231242123628882020559741021223419364507292649) (245758567474075397458367253608505923217161403510594334343916318004201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245758567474075397458367253608505923217161403510594334343916318004201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (245758567474075397458367253608505923217161403510594334343916318004201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (221758060158038829231242123628882020559741021223419364507292649 : Int) * 245758567474075397458367253608505923217161403510594334343916318004201 = (221758060158038829231242123628882020559741021223419364507292649 : Int) * 245758567474075397458367253608505923217161403510594334343916318004201 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P07LogP2 * (q11EdgeEndpoint0082P07LogY ^ 2)) = q11EdgeEndpoint0082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P07LogY ^ 2) 2 q11EdgeEndpoint0082P07LogP2 q11EdgeEndpoint0082P07LogP3 q11EdgeEndpoint0082P07LogP2_exact hBridge19
theorem q11EdgeEndpoint0082P07LogP4_exact : (q11EdgeEndpoint0082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P07LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogP4 = N3.frac (134226794421757213932036521069001971813172760109364086850955443847351052199057864801) (15393766303494525129174248048356510394028079047281117986797699384319370421948130401035925601) := by simp only [q11EdgeEndpoint0082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P07LogP3 = N3.frac (221758060158038829231242123628882020559741021223419364507292649) (245758567474075397458367253608505923217161403510594334343916318004201) := by simp only [q11EdgeEndpoint0082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge10 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge9.trans hBridge8
  have hInt11 : (245758567474075397458367253608505923217161403510594334343916318004201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15393766303494525129174248048356510394028079047281117986797699384319370421948130401035925601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (221758060158038829231242123628882020559741021223419364507292649 : Int) * (605284851094470725049 : Int) * (15393766303494525129174248048356510394028079047281117986797699384319370421948130401035925601 : Int) = (134226794421757213932036521069001971813172760109364086850955443847351052199057864801 : Int) * 245758567474075397458367253608505923217161403510594334343916318004201 * 62637760553834544041401 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07LogP3 * (q11EdgeEndpoint0082P07LogY ^ 2)) = N3.frac (134226794421757213932036521069001971813172760109364086850955443847351052199057864801) (15393766303494525129174248048356510394028079047281117986797699384319370421948130401035925601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15393766303494525129174248048356510394028079047281117986797699384319370421948130401035925601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15393766303494525129174248048356510394028079047281117986797699384319370421948130401035925601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (134226794421757213932036521069001971813172760109364086850955443847351052199057864801 : Int) * 15393766303494525129174248048356510394028079047281117986797699384319370421948130401035925601 = (134226794421757213932036521069001971813172760109364086850955443847351052199057864801 : Int) * 15393766303494525129174248048356510394028079047281117986797699384319370421948130401035925601 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P07LogP3 * (q11EdgeEndpoint0082P07LogY ^ 2)) = q11EdgeEndpoint0082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P07LogY ^ 2) 3 q11EdgeEndpoint0082P07LogP3 q11EdgeEndpoint0082P07LogP4 q11EdgeEndpoint0082P07LogP3_exact hBridge19
theorem q11EdgeEndpoint0082P07LogP5_exact : (q11EdgeEndpoint0082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P07LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogP5 = N3.frac (81245445274461448983054322482614913582178654776056276830959794855914316353652822015729472013456286100249) (964231047739976768130958797577161091775997175582432690158766383251931912376096544725728706322637289581049299807001) := by simp only [q11EdgeEndpoint0082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P07LogP4 = N3.frac (134226794421757213932036521069001971813172760109364086850955443847351052199057864801) (15393766303494525129174248048356510394028079047281117986797699384319370421948130401035925601) := by simp only [q11EdgeEndpoint0082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge10 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge9.trans hBridge8
  have hInt11 : (15393766303494525129174248048356510394028079047281117986797699384319370421948130401035925601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (964231047739976768130958797577161091775997175582432690158766383251931912376096544725728706322637289581049299807001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (134226794421757213932036521069001971813172760109364086850955443847351052199057864801 : Int) * (605284851094470725049 : Int) * (964231047739976768130958797577161091775997175582432690158766383251931912376096544725728706322637289581049299807001 : Int) = (81245445274461448983054322482614913582178654776056276830959794855914316353652822015729472013456286100249 : Int) * 15393766303494525129174248048356510394028079047281117986797699384319370421948130401035925601 * 62637760553834544041401 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07LogP4 * (q11EdgeEndpoint0082P07LogY ^ 2)) = N3.frac (81245445274461448983054322482614913582178654776056276830959794855914316353652822015729472013456286100249) (964231047739976768130958797577161091775997175582432690158766383251931912376096544725728706322637289581049299807001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (964231047739976768130958797577161091775997175582432690158766383251931912376096544725728706322637289581049299807001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (964231047739976768130958797577161091775997175582432690158766383251931912376096544725728706322637289581049299807001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (81245445274461448983054322482614913582178654776056276830959794855914316353652822015729472013456286100249 : Int) * 964231047739976768130958797577161091775997175582432690158766383251931912376096544725728706322637289581049299807001 = (81245445274461448983054322482614913582178654776056276830959794855914316353652822015729472013456286100249 : Int) * 964231047739976768130958797577161091775997175582432690158766383251931912376096544725728706322637289581049299807001 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P07LogP4 * (q11EdgeEndpoint0082P07LogY ^ 2)) = q11EdgeEndpoint0082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P07LogY ^ 2) 4 q11EdgeEndpoint0082P07LogP4 q11EdgeEndpoint0082P07LogP5 q11EdgeEndpoint0082P07LogP4_exact hBridge19
theorem q11EdgeEndpoint0082P07LogP6_exact : (q11EdgeEndpoint0082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P07LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082P07LogP6 = N3.frac (49176637245056368374959360997223783617452975895074557250987754813400895273494137631269073119424471030951756260256303729437201) (60397273486909669883395039288412874064328028101603871306921773041264493939880999948236079984180173293925900912458871383834708903853648401) := by simp only [q11EdgeEndpoint0082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P07LogP5 = N3.frac (81245445274461448983054322482614913582178654776056276830959794855914316353652822015729472013456286100249) (964231047739976768130958797577161091775997175582432690158766383251931912376096544725728706322637289581049299807001) := by simp only [q11EdgeEndpoint0082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge10 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge9.trans hBridge8
  have hInt11 : (964231047739976768130958797577161091775997175582432690158766383251931912376096544725728706322637289581049299807001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (60397273486909669883395039288412874064328028101603871306921773041264493939880999948236079984180173293925900912458871383834708903853648401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (81245445274461448983054322482614913582178654776056276830959794855914316353652822015729472013456286100249 : Int) * (605284851094470725049 : Int) * (60397273486909669883395039288412874064328028101603871306921773041264493939880999948236079984180173293925900912458871383834708903853648401 : Int) = (49176637245056368374959360997223783617452975895074557250987754813400895273494137631269073119424471030951756260256303729437201 : Int) * 964231047739976768130958797577161091775997175582432690158766383251931912376096544725728706322637289581049299807001 * 62637760553834544041401 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07LogP5 * (q11EdgeEndpoint0082P07LogY ^ 2)) = N3.frac (49176637245056368374959360997223783617452975895074557250987754813400895273494137631269073119424471030951756260256303729437201) (60397273486909669883395039288412874064328028101603871306921773041264493939880999948236079984180173293925900912458871383834708903853648401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60397273486909669883395039288412874064328028101603871306921773041264493939880999948236079984180173293925900912458871383834708903853648401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (60397273486909669883395039288412874064328028101603871306921773041264493939880999948236079984180173293925900912458871383834708903853648401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49176637245056368374959360997223783617452975895074557250987754813400895273494137631269073119424471030951756260256303729437201 : Int) * 60397273486909669883395039288412874064328028101603871306921773041264493939880999948236079984180173293925900912458871383834708903853648401 = (49176637245056368374959360997223783617452975895074557250987754813400895273494137631269073119424471030951756260256303729437201 : Int) * 60397273486909669883395039288412874064328028101603871306921773041264493939880999948236079984180173293925900912458871383834708903853648401 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P07LogP5 * (q11EdgeEndpoint0082P07LogY ^ 2)) = q11EdgeEndpoint0082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P07LogY ^ 2) 5 q11EdgeEndpoint0082P07LogP5 q11EdgeEndpoint0082P07LogP6 q11EdgeEndpoint0082P07LogP5_exact hBridge19
def q11EdgeEndpoint0082P07LogPositive : QI := ⟨((136313729887 : Rat) / 274877906944), ((272627459775 : Rat) / 549755813888)⟩
theorem q11EdgeEndpoint0082P07LogPositive_exact : logPos q11EdgeEndpoint0082P07LogArgument q11EdgeEndpoint0082P07LogK = q11EdgeEndpoint0082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082P07LogArgument q11EdgeEndpoint0082P07LogK q11EdgeEndpoint0082P07LogDown q11EdgeEndpoint0082P07LogUp q11EdgeEndpoint0082P07LogY q11EdgeEndpoint0082P07LogH0 q11EdgeEndpoint0082P07LogP6 q11EdgeEndpoint0082P07LogPositive
    q11EdgeEndpoint0082P07LogDown_exact q11EdgeEndpoint0082P07LogUp_exact q11EdgeEndpoint0082P07LogY_exact q11EdgeEndpoint0082P07LogH0_exact q11EdgeEndpoint0082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P07LogDown = N3.frac (112836415979) (137438953472) := by simp only [q11EdgeEndpoint0082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P07LogUp = N3.frac (902691327833) (1099511627776) := by simp only [q11EdgeEndpoint0082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P07LogY = N3.frac (-24602537493) (250275369451) := by simp only [q11EdgeEndpoint0082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P07LogH0 = N3.frac (372431694965801254518257935834881174449691434945357033241520133001838117466721692781350111111492074872937661294325292) (371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385) := by simp only [q11EdgeEndpoint0082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082P07LogP6 = N3.frac (49176637245056368374959360997223783617452975895074557250987754813400895273494137631269073119424471030951756260256303729437201) (60397273486909669883395039288412874064328028101603871306921773041264493939880999948236079984180173293925900912458871383834708903853648401) := by simp only [q11EdgeEndpoint0082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (112836415979 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (250275369451 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-24602537493 : Int) * 1 < (0 : Int) * 250275369451 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpoint0082P07LogY) = N3.frac (24602537493) (250275369451) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-24602537493) (250275369451))
  have hInt18 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-24602537493 : Int) * (372431694965801254518257935834881174449691434945357033241520133001838117466721692781350111111492074872937661294325292 : Int) * (92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635 : Int) = (-9162764738977664717071876519422452351598407170524116816595746396492068922891558626449593559780199675233812023045372904568172956 : Int) * 250275369451 * 371228953379891055730419137067207020333758912599236585711125057551993786264797169719405551934215356488703980425695385 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogH0) = N3.frac (-9162764738977664717071876519422452351598407170524116816595746396492068922891558626449593559780199675233812023045372904568172956) (92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-9162764738977664717071876519422452351598407170524116816595746396492068922891558626449593559780199675233812023045372904568172956 : Int) * (92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635 : Int) = (-18325529477955329434143753038844904703196814341048233633191492792984137845783117252899187119560399350467624046090745809136345912 : Int) * 1 * 92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogH0)) = N3.frac (-18325529477955329434143753038844904703196814341048233633191492792984137845783117252899187119560399350467624046090745809136345912) (92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (60397273486909669883395039288412874064328028101603871306921773041264493939880999948236079984180173293925900912458871383834708903853648401 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15115949935769404642331141548088192199874433173183219056991704961458443089012267845020096793808679106486508465083662044431723400029011091194530397851 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24602537493 : Int) * (49176637245056368374959360997223783617452975895074557250987754813400895273494137631269073119424471030951756260256303729437201 : Int) * (15115949935769404642331141548088192199874433173183219056991704961458443089012267845020096793808679106486508465083662044431723400029011091194530397851 : Int) = (1209870061601159531843357161285520005359706008622997028797801249080586744805906010188999580591999015120682946867153178293074465391477093 : Int) * 250275369451 * 60397273486909669883395039288412874064328028101603871306921773041264493939880999948236079984180173293925900912458871383834708903853648401 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpoint0082P07LogY) * q11EdgeEndpoint0082P07LogP6) = N3.frac (1209870061601159531843357161285520005359706008622997028797801249080586744805906010188999580591999015120682946867153178293074465391477093) (15115949935769404642331141548088192199874433173183219056991704961458443089012267845020096793808679106486508465083662044431723400029011091194530397851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (250275369451 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-24602537493 : Int) * (-24602537493 : Int) * (62637760553834544041401 : Int) = (605284851094470725049 : Int) * 250275369451 * 250275369451 := by decide +kernel
  have hBridge37 : (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) = N3.frac (605284851094470725049) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpoint0082P07LogY ^ 2) = (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogY) := pow_two q11EdgeEndpoint0082P07LogY
  have hBridge39 : (q11EdgeEndpoint0082P07LogY ^ 2) = N3.frac (605284851094470725049) (62637760553834544041401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 62637760553834544041401 - (605284851094470725049 : Int) * 1) * (62637760553834544041401 : Int) = (62032475702740073316352 : Int) * 1 * 62637760553834544041401 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpoint0082P07LogY ^ 2)) = N3.frac (62032475702740073316352) (62637760553834544041401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15115949935769404642331141548088192199874433173183219056991704961458443089012267845020096793808679106486508465083662044431723400029011091194530397851 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (62637760553834544041401 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (14969880609134393756019228269369155279986846835142000666339068300110643222579281334116569600725420448246170317012152963265120544122792673781588426752 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (62032475702740073316352 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1209870061601159531843357161285520005359706008622997028797801249080586744805906010188999580591999015120682946867153178293074465391477093 : Int) * 62637760553834544041401 * (14969880609134393756019228269369155279986846835142000666339068300110643222579281334116569600725420448246170317012152963265120544122792673781588426752 : Int) = (1209870061601159531843357161285520005359706008622997028797801249080586744805906010188999580591999015120682946867153178293074465391477093 : Int) * 15115949935769404642331141548088192199874433173183219056991704961458443089012267845020096793808679106486508465083662044431723400029011091194530397851 * (62032475702740073316352 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpoint0082P07LogY) * q11EdgeEndpoint0082P07LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P07LogY ^ 2))) = N3.frac (1209870061601159531843357161285520005359706008622997028797801249080586744805906010188999580591999015120682946867153178293074465391477093) (14969880609134393756019228269369155279986846835142000666339068300110643222579281334116569600725420448246170317012152963265120544122792673781588426752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (14969880609134393756019228269369155279986846835142000666339068300110643222579281334116569600725420448246170317012152963265120544122792673781588426752 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (7484940304567196878009614134684577639993423417571000333169534150055321611289640667058284800362710224123085158506076481632560272061396336890794213376 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1209870061601159531843357161285520005359706008622997028797801249080586744805906010188999580591999015120682946867153178293074465391477093 : Int) * (7484940304567196878009614134684577639993423417571000333169534150055321611289640667058284800362710224123085158506076481632560272061396336890794213376 : Int) = (1209870061601159531843357161285520005359706008622997028797801249080586744805906010188999580591999015120682946867153178293074465391477093 : Int) * 1 * 14969880609134393756019228269369155279986846835142000666339068300110643222579281334116569600725420448246170317012152963265120544122792673781588426752 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpoint0082P07LogY) * q11EdgeEndpoint0082P07LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P07LogY ^ 2)))) = N3.frac (1209870061601159531843357161285520005359706008622997028797801249080586744805906010188999580591999015120682946867153178293074465391477093) (7484940304567196878009614134684577639993423417571000333169534150055321611289640667058284800362710224123085158506076481632560272061396336890794213376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeEndpoint0082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeEndpoint0082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeEndpoint0082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpoint0082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((902691327833 : Int) * 137438953472 - (112836415979 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeEndpoint0082P07LogUp - q11EdgeEndpoint0082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (902691327832 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (112836415979 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (902691327832 : Int) = (1 : Int) * 1099511627776 * (112836415979 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P07LogUp - q11EdgeEndpoint0082P07LogDown) / q11EdgeEndpoint0082P07LogDown) = N3.frac (1) (902691327832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7484940304567196878009614134684577639993423417571000333169534150055321611289640667058284800362710224123085158506076481632560272061396336890794213376 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (411671716751195828290528777407651770199638287966405018324324378253042688620930236688205664019949062326769683717834206489790814963376798528993681735680 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-18325529477955329434143753038844904703196814341048233633191492792984137845783117252899187119560399350467624046090745809136345912 : Int) * 7484940304567196878009614134684577639993423417571000333169534150055321611289640667058284800362710224123085158506076481632560272061396336890794213376 - (1209870061601159531843357161285520005359706008622997028797801249080586744805906010188999580591999015120682946867153178293074465391477093 : Int) * 92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635) * (411671716751195828290528777407651770199638287966405018324324378253042688620930236688205664019949062326769683717834206489790814963376798528993681735680 : Int) = (-81198425863003039506215528451942431789622384588719924023796526066784191994637798131417613314386638614618098378150580329370909577899805621598879665331 : Int) * 92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635 * 7484940304567196878009614134684577639993423417571000333169534150055321611289640667058284800362710224123085158506076481632560272061396336890794213376 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P07LogY) * q11EdgeEndpoint0082P07LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P07LogY ^ 2))))) = N3.frac (-81198425863003039506215528451942431789622384588719924023796526066784191994637798131417613314386638614618098378150580329370909577899805621598879665331) (411671716751195828290528777407651770199638287966405018324324378253042688620930236688205664019949062326769683717834206489790814963376798528993681735680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpoint0082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (411671716751195828290528777407651770199638287966405018324324378253042688620930236688205664019949062326769683717834206489790814963376798528993681735680 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (39260074305648405865719678631558587093318775936737539131576955628685253965466521900959555055613428337742775317939205788592416282975845196627968000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-81198425863003039506215528451942431789622384588719924023796526066784191994637798131417613314386638614618098378150580329370909577899805621598879665331 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 411671716751195828290528777407651770199638287966405018324324378253042688620930236688205664019949062326769683717834206489790814963376798528993681735680) * (39260074305648405865719678631558587093318775936737539131576955628685253965466521900959555055613428337742775317939205788592416282975845196627968000000000000000000000 : Int) = (19469324485717845660744156302825817259057542928986157434691052228099922454924985752801995121556938512326132599401491557888335635938569344756493953995641226532302781 : Int) * 411671716751195828290528777407651770199638287966405018324324378253042688620930236688205664019949062326769683717834206489790814963376798528993681735680 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P07LogY) * q11EdgeEndpoint0082P07LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P07LogY ^ 2))))) + ((q11EdgeEndpoint0082P07LogK : Rat) * L2.lo)) = N3.frac (19469324485717845660744156302825817259057542928986157434691052228099922454924985752801995121556938512326132599401491557888335635938569344756493953995641226532302781) (39260074305648405865719678631558587093318775936737539131576955628685253965466521900959555055613428337742775317939205788592416282975845196627968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7484940304567196878009614134684577639993423417571000333169534150055321611289640667058284800362710224123085158506076481632560272061396336890794213376 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (58810245250170832612932682486807395742805469709486431189189196893291812660132890955457952002849866046681383388262029498541544994768114075570525962240 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-18325529477955329434143753038844904703196814341048233633191492792984137845783117252899187119560399350467624046090745809136345912 : Int) * 7484940304567196878009614134684577639993423417571000333169534150055321611289640667058284800362710224123085158506076481632560272061396336890794213376 + (1209870061601159531843357161285520005359706008622997028797801249080586744805906010188999580591999015120682946867153178293074465391477093 : Int) * 92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635) * (58810245250170832612932682486807395742805469709486431189189196893291812660132890955457952002849866046681383388262029498541544994768114075570525962240 : Int) = (-11599775123267136257062771557634237500268711055447193766121142341945204836748419084212709093323692665821854069498186457887931818326795347200831026443 : Int) * 92909463458060289127061080188575845630732381178337955189407651339688882499078440967103374514436315993008058809215184734460683635 * 7484940304567196878009614134684577639993423417571000333169534150055321611289640667058284800362710224123085158506076481632560272061396336890794213376 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P07LogY) * q11EdgeEndpoint0082P07LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P07LogY ^ 2))))) = N3.frac (-11599775123267136257062771557634237500268711055447193766121142341945204836748419084212709093323692665821854069498186457887931818326795347200831026443) (58810245250170832612932682486807395742805469709486431189189196893291812660132890955457952002849866046681383388262029498541544994768114075570525962240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (58810245250170832612932682486807395742805469709486431189189196893291812660132890955457952002849866046681383388262029498541544994768114075570525962240 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (902691327832 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (411671716751195828290528777407651770199638287966405018324324378253042688620930236688205664019949062326769683717834206489790814963376798528993681735680 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-11599775123267136257062771557634237500268711055447193766121142341945204836748419084212709093323692665821854069498186457887931818326795347200831026443 : Int) * 902691327832 + (1 : Int) * 58810245250170832612932682486807395742805469709486431189189196893291812660132890955457952002849866046681383388262029498541544994768114075570525962240) * (411671716751195828290528777407651770199638287966405018324324378253042688620930236688205664019949062326769683717834206489790814963376798528993681735680 : Int) = (-81198425862413904534249371178414483384161701079788024854631805009417554602249065775605159477160276540306414078413372202644066817589159338508528726861 : Int) * 58810245250170832612932682486807395742805469709486431189189196893291812660132890955457952002849866046681383388262029498541544994768114075570525962240 * 902691327832 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P07LogY) * q11EdgeEndpoint0082P07LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P07LogY ^ 2))))) + ((q11EdgeEndpoint0082P07LogUp - q11EdgeEndpoint0082P07LogDown) / q11EdgeEndpoint0082P07LogDown)) = N3.frac (-81198425862413904534249371178414483384161701079788024854631805009417554602249065775605159477160276540306414078413372202644066817589159338508528726861) (411671716751195828290528777407651770199638287966405018324324378253042688620930236688205664019949062326769683717834206489790814963376798528993681735680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpoint0082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (411671716751195828290528777407651770199638287966405018324324378253042688620930236688205664019949062326769683717834206489790814963376798528993681735680 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (39260074305648405865719678631558587093318775936737539131576955628685253965466521900959555055613428337742775317939205788592416282975845196627968000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-81198425862413904534249371178414483384161701079788024854631805009417554602249065775605159477160276540306414078413372202644066817589159338508528726861 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 411671716751195828290528777407651770199638287966405018324324378253042688620930236688205664019949062326769683717834206489790814963376798528993681735680) * (39260074305648405865719678631558587093318775936737539131576955628685253965466521900959555055613428337742775317939205788592416282975845196627968000000000000000000000 : Int) = (19469324485774029949949500406665609914406436312616867172408142772355469254652717146050123681227128590203166783261999254903488800232667291837119655273696112256274499 : Int) * 411671716751195828290528777407651770199638287966405018324324378253042688620930236688205664019949062326769683717834206489790814963376798528993681735680 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P07LogY) * q11EdgeEndpoint0082P07LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P07LogY ^ 2))))) + ((q11EdgeEndpoint0082P07LogUp - q11EdgeEndpoint0082P07LogDown) / q11EdgeEndpoint0082P07LogDown)) + ((q11EdgeEndpoint0082P07LogK : Rat) * L2.hi)) = N3.frac (19469324485774029949949500406665609914406436312616867172408142772355469254652717146050123681227128590203166783261999254903488800232667291837119655273696112256274499) (39260074305648405865719678631558587093318775936737539131576955628685253965466521900959555055613428337742775317939205788592416282975845196627968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (39260074305648405865719678631558587093318775936737539131576955628685253965466521900959555055613428337742775317939205788592416282975845196627968000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (545254919548 : Int) * 39260074305648405865719678631558587093318775936737539131576955628685253965466521900959555055613428337742775317939205788592416282975845196627968000000000000000000000 ≤ (19469324485717845660744156302825817259057542928986157434691052228099922454924985752801995121556938512326132599401491557888335635938569344756493953995641226532302781 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (19469324485717845660744156302825817259057542928986157434691052228099922454924985752801995121556938512326132599401491557888335635938569344756493953995641226532302781 : Int) * 1099511627776 < ((545254919548 : Int)+1) * 39260074305648405865719678631558587093318775936737539131576955628685253965466521900959555055613428337742775317939205788592416282975845196627968000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P07LogY) * q11EdgeEndpoint0082P07LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P07LogY ^ 2))))) + ((q11EdgeEndpoint0082P07LogK : Rat) * L2.lo))) = N3.frac (545254919548) 1099511627776 := root129_rdn_cert (545254919548 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (39260074305648405865719678631558587093318775936737539131576955628685253965466521900959555055613428337742775317939205788592416282975845196627968000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((545254919550 : Int)-1) * 39260074305648405865719678631558587093318775936737539131576955628685253965466521900959555055613428337742775317939205788592416282975845196627968000000000000000000000 < (19469324485774029949949500406665609914406436312616867172408142772355469254652717146050123681227128590203166783261999254903488800232667291837119655273696112256274499 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (19469324485774029949949500406665609914406436312616867172408142772355469254652717146050123681227128590203166783261999254903488800232667291837119655273696112256274499 : Int) * 1099511627776 ≤ (545254919550 : Int) * 39260074305648405865719678631558587093318775936737539131576955628685253965466521900959555055613428337742775317939205788592416282975845196627968000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P07LogY) * q11EdgeEndpoint0082P07LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P07LogY ^ 2))))) + ((q11EdgeEndpoint0082P07LogUp - q11EdgeEndpoint0082P07LogDown) / q11EdgeEndpoint0082P07LogDown)) + ((q11EdgeEndpoint0082P07LogK : Rat) * L2.hi))) = N3.frac (545254919550) 1099511627776 := root129_rup_cert (545254919550 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpoint0082P07LogPositive.lo = N3.frac (136313729887) (274877906944) := by simp only [q11EdgeEndpoint0082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpoint0082P07LogPositive.hi = N3.frac (272627459775) (549755813888) := by simp only [q11EdgeEndpoint0082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (545254919548 : Int) * 274877906944 = (136313729887 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P07LogY) * q11EdgeEndpoint0082P07LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P07LogY ^ 2))))) + ((q11EdgeEndpoint0082P07LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (545254919550 : Int) * 549755813888 = (272627459775 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P07LogY * q11EdgeEndpoint0082P07LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P07LogY) * q11EdgeEndpoint0082P07LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P07LogY ^ 2))))) + ((q11EdgeEndpoint0082P07LogUp - q11EdgeEndpoint0082P07LogDown) / q11EdgeEndpoint0082P07LogDown)) + ((q11EdgeEndpoint0082P07LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpoint0082P07LogValue : QI := ⟨((136313729887 : Rat) / 274877906944), ((272627459775 : Rat) / 549755813888)⟩
theorem q11EdgeEndpoint0082P07LogValue_exact : logI q11EdgeEndpoint0082P07LogArgument = q11EdgeEndpoint0082P07LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082P07LogArgument q11EdgeEndpoint0082P07LogK q11EdgeEndpoint0082P07LogPositive q11EdgeEndpoint0082P07LogValue q11EdgeEndpoint0082P07LogK_exact q11EdgeEndpoint0082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P07LogArgument = N3.frac (41049649) (25000000) := by simp only [q11EdgeEndpoint0082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (41049649 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P07LogPositive.lo = N3.frac (136313729887) (274877906944) := by simp only [q11EdgeEndpoint0082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P07LogPositive.hi = N3.frac (272627459775) (549755813888) := by simp only [q11EdgeEndpoint0082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P07LogValue.lo = N3.frac (136313729887) (274877906944) := by simp only [q11EdgeEndpoint0082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P07LogValue.hi = N3.frac (272627459775) (549755813888) := by simp only [q11EdgeEndpoint0082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (136313729887 : Int) * 274877906944 = (136313729887 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P07LogPositive.lo = q11EdgeEndpoint0082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (272627459775 : Int) * 549755813888 = (272627459775 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P07LogPositive.hi = q11EdgeEndpoint0082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082P07AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082P07AtanArgument = q11EdgeEndpoint0082P07AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P07AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P07AtanArgument = q11EdgeEndpoint0082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P07AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082P07AtanMagnitude = q11EdgeEndpoint0082P07AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P07AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P07AtanMagnitude = q11EdgeEndpoint0082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P07AtanIndex_exact : atIdx q11EdgeEndpoint0082P07AtanReduced = q11EdgeEndpoint0082P07AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082P07AtanIndex]
theorem q11EdgeEndpoint0082P07AtanRatio_exact : (q11EdgeEndpoint0082P07AtanReduced - (q11EdgeEndpoint0082P07AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082P07AtanReduced * ((q11EdgeEndpoint0082P07AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082P07AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P07AtanReduced - ((q11EdgeEndpoint0082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P07AtanReduced * ((q11EdgeEndpoint0082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082P07AtanReduced * ((q11EdgeEndpoint0082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P07AtanReduced - ((q11EdgeEndpoint0082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P07AtanReduced * ((q11EdgeEndpoint0082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082P07AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P07AtanReduced - ((q11EdgeEndpoint0082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P07AtanReduced * ((q11EdgeEndpoint0082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082P07AtanDown_exact : rdn q11EdgeEndpoint0082P07AtanRatio = q11EdgeEndpoint0082P07AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082P07AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082P07AtanRatio) = q11EdgeEndpoint0082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082P07AtanUp_exact : rup q11EdgeEndpoint0082P07AtanRatio = q11EdgeEndpoint0082P07AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082P07AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P07AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082P07AtanRatio) = q11EdgeEndpoint0082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082P07AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082P07AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082P07AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082P07AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P07AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P07AtanH6_exact : hsum (-q11EdgeEndpoint0082P07AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082P07AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082P07AtanH5_exact : hsum (-q11EdgeEndpoint0082P07AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082P07AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH6)) = q11EdgeEndpoint0082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P07AtanDown ^ 2) 5 0 q11EdgeEndpoint0082P07AtanH6 q11EdgeEndpoint0082P07AtanH5 q11EdgeEndpoint0082P07AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082P07AtanH4_exact : hsum (-q11EdgeEndpoint0082P07AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082P07AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P07AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH5)) = q11EdgeEndpoint0082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P07AtanDown ^ 2) 4 1 q11EdgeEndpoint0082P07AtanH5 q11EdgeEndpoint0082P07AtanH4 q11EdgeEndpoint0082P07AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082P07AtanH3_exact : hsum (-q11EdgeEndpoint0082P07AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082P07AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P07AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P07AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH4)) = q11EdgeEndpoint0082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P07AtanDown ^ 2) 3 2 q11EdgeEndpoint0082P07AtanH4 q11EdgeEndpoint0082P07AtanH3 q11EdgeEndpoint0082P07AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082P07AtanH2_exact : hsum (-q11EdgeEndpoint0082P07AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082P07AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P07AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P07AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH3)) = q11EdgeEndpoint0082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P07AtanDown ^ 2) 2 3 q11EdgeEndpoint0082P07AtanH3 q11EdgeEndpoint0082P07AtanH2 q11EdgeEndpoint0082P07AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082P07AtanH1_exact : hsum (-q11EdgeEndpoint0082P07AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082P07AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P07AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P07AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH2)) = q11EdgeEndpoint0082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P07AtanDown ^ 2) 1 4 q11EdgeEndpoint0082P07AtanH2 q11EdgeEndpoint0082P07AtanH1 q11EdgeEndpoint0082P07AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082P07AtanH0_exact : hsum (-q11EdgeEndpoint0082P07AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082P07AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P07AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P07AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P07AtanDown ^ 2)) * q11EdgeEndpoint0082P07AtanH1)) = q11EdgeEndpoint0082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P07AtanDown ^ 2) 0 5 q11EdgeEndpoint0082P07AtanH1 q11EdgeEndpoint0082P07AtanH0 q11EdgeEndpoint0082P07AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082P07AtanP0_exact : (q11EdgeEndpoint0082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P07AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P07AtanP1_exact : (q11EdgeEndpoint0082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P07AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07AtanP0 * (q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P07AtanP0 * (q11EdgeEndpoint0082P07AtanDown ^ 2)) = q11EdgeEndpoint0082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P07AtanDown ^ 2) 0 q11EdgeEndpoint0082P07AtanP0 q11EdgeEndpoint0082P07AtanP1 q11EdgeEndpoint0082P07AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082P07AtanP2_exact : (q11EdgeEndpoint0082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P07AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P07AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07AtanP1 * (q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P07AtanP1 * (q11EdgeEndpoint0082P07AtanDown ^ 2)) = q11EdgeEndpoint0082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P07AtanDown ^ 2) 1 q11EdgeEndpoint0082P07AtanP1 q11EdgeEndpoint0082P07AtanP2 q11EdgeEndpoint0082P07AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082P07AtanP3_exact : (q11EdgeEndpoint0082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P07AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P07AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07AtanP2 * (q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P07AtanP2 * (q11EdgeEndpoint0082P07AtanDown ^ 2)) = q11EdgeEndpoint0082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P07AtanDown ^ 2) 2 q11EdgeEndpoint0082P07AtanP2 q11EdgeEndpoint0082P07AtanP3 q11EdgeEndpoint0082P07AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082P07AtanP4_exact : (q11EdgeEndpoint0082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P07AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P07AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07AtanP3 * (q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P07AtanP3 * (q11EdgeEndpoint0082P07AtanDown ^ 2)) = q11EdgeEndpoint0082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P07AtanDown ^ 2) 3 q11EdgeEndpoint0082P07AtanP3 q11EdgeEndpoint0082P07AtanP4 q11EdgeEndpoint0082P07AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082P07AtanP5_exact : (q11EdgeEndpoint0082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P07AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P07AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07AtanP4 * (q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P07AtanP4 * (q11EdgeEndpoint0082P07AtanDown ^ 2)) = q11EdgeEndpoint0082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P07AtanDown ^ 2) 4 q11EdgeEndpoint0082P07AtanP4 q11EdgeEndpoint0082P07AtanP5 q11EdgeEndpoint0082P07AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082P07AtanP6_exact : (q11EdgeEndpoint0082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P07AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082P07AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P07AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanDown) := pow_two q11EdgeEndpoint0082P07AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P07AtanP5 * (q11EdgeEndpoint0082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P07AtanP5 * (q11EdgeEndpoint0082P07AtanDown ^ 2)) = q11EdgeEndpoint0082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P07AtanDown ^ 2) 5 q11EdgeEndpoint0082P07AtanP5 q11EdgeEndpoint0082P07AtanP6 q11EdgeEndpoint0082P07AtanP5_exact hBridge19
def q11EdgeEndpoint0082P07AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P07AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P07AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P07AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082P07AtanSeries_exact : atser q11EdgeEndpoint0082P07AtanRatio = q11EdgeEndpoint0082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082P07AtanRatio q11EdgeEndpoint0082P07AtanDown q11EdgeEndpoint0082P07AtanUp q11EdgeEndpoint0082P07AtanH0 q11EdgeEndpoint0082P07AtanP6 q11EdgeEndpoint0082P07AtanSeries
    q11EdgeEndpoint0082P07AtanDown_exact q11EdgeEndpoint0082P07AtanUp_exact q11EdgeEndpoint0082P07AtanH0_exact q11EdgeEndpoint0082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P07AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P07AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P07AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanH0) - ((q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanH0) + ((q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082P07AtanUp - q11EdgeEndpoint0082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanH0) + ((q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P07AtanUp - q11EdgeEndpoint0082P07AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082P07AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082P07AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanH0) - ((q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanH0) + ((q11EdgeEndpoint0082P07AtanDown * q11EdgeEndpoint0082P07AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P07AtanUp - q11EdgeEndpoint0082P07AtanDown)) = q11EdgeEndpoint0082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082P07AtanShifted_exact : atanS q11EdgeEndpoint0082P07AtanReduced = q11EdgeEndpoint0082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082P07AtanReduced q11EdgeEndpoint0082P07AtanRatio q11EdgeEndpoint0082P07AtanIndex q11EdgeEndpoint0082P07AtanSeries q11EdgeEndpoint0082P07AtanShifted
    q11EdgeEndpoint0082P07AtanIndex_exact q11EdgeEndpoint0082P07AtanRatio_exact q11EdgeEndpoint0082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P07AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P07AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082P07AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082P07AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082P07AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082P07AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082P07AtanSeries.lo) = q11EdgeEndpoint0082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082P07AtanSeries.hi) = q11EdgeEndpoint0082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082P07AtanPositive_exact : atanP q11EdgeEndpoint0082P07AtanMagnitude = q11EdgeEndpoint0082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082P07AtanMagnitude q11EdgeEndpoint0082P07AtanReduced q11EdgeEndpoint0082P07AtanShifted q11EdgeEndpoint0082P07AtanPositive
    q11EdgeEndpoint0082P07AtanReduced_exact q11EdgeEndpoint0082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P07AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P07AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P07AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P07AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P07AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P07AtanShifted.lo = q11EdgeEndpoint0082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P07AtanShifted.hi = q11EdgeEndpoint0082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082P07AtanValue_exact : atanI q11EdgeEndpoint0082P07AtanArgument = q11EdgeEndpoint0082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082P07AtanArgument q11EdgeEndpoint0082P07AtanMagnitude q11EdgeEndpoint0082P07AtanPositive q11EdgeEndpoint0082P07AtanValue
    q11EdgeEndpoint0082P07AtanMagnitude_exact q11EdgeEndpoint0082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P07AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P07AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P07AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082P07AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082P07AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082P07AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082P07AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082P07AtanPositive.lo) = q11EdgeEndpoint0082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082P07AtanPositive.hi) = q11EdgeEndpoint0082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082P07 : EV := ⟨⟨((-529784686439 : Rat) / 549755813888), ((-264892343219 : Rat) / 274877906944)⟩, ⟨((136313729887 : Rat) / 549755813888), ((272627459775 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082P07AtU_exact : edge q11EdgeEndpoint0082P07U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P07 := by
  refine q11Edge082_exact q11EdgeEndpoint0082P07U q11EdgeEndpoint0082Y q11EdgeEndpoint0082P07LogArgument q11EdgeEndpoint0082P07AtanArgument q11EdgeEndpoint0082P07LogValue q11EdgeEndpoint0082P07AtanValue q11EdgeEndpoint0082P07
    q11EdgeEndpoint0082P07LogArgument_exact q11EdgeEndpoint0082P07AtanArgument_exact q11EdgeEndpoint0082P07LogValue_exact q11EdgeEndpoint0082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P07U = N3.frac (6407) (5000) := by simp only [q11EdgeEndpoint0082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (5000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 5000 ≤ (6407 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082P07LogValue.lo = N3.frac (136313729887) (274877906944) := by simp only [q11EdgeEndpoint0082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082P07LogValue.hi = N3.frac (272627459775) (549755813888) := by simp only [q11EdgeEndpoint0082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (136313729887 : Int) * (549755813888 : Int) = (136313729887 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.lo) = N3.frac (136313729887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (272627459775 : Int) * (1099511627776 : Int) = (272627459775 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.hi) = N3.frac (272627459775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082P07AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082P07AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((136313729887 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413442084001 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.lo) - (1 : Rat)) = N3.frac (-413442084001) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6407 : Int) * (-413442084001 : Int) * (2748779069440000 : Int) = (-2648923432194407 : Int) * 5000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.lo) - (1 : Rat))) = N3.frac (-2648923432194407) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P07AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-2648923432194407 : Int) * 1 + (0 : Int) * 2748779069440000) * (2748779069440000 : Int) = (-2648923432194407 : Int) * 2748779069440000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P07AtanValue.lo)) = N3.frac (-2648923432194407) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((272627459775 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826884168001 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.hi) - (1 : Rat)) = N3.frac (-826884168001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (6407 : Int) * (-826884168001 : Int) * (5497558138880000 : Int) = (-5297846864382407 : Int) * 5000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.hi) - (1 : Rat))) = N3.frac (-5297846864382407) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P07AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-5297846864382407 : Int) * 1 + (0 : Int) * 5497558138880000) * (5497558138880000 : Int) = (-5297846864382407 : Int) * 5497558138880000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P07AtanValue.hi)) = N3.frac (-5297846864382407) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748779069440000 : Nat) := by decide +kernel
  have hInt79 : (-1059569372878 : Int) * 2748779069440000 ≤ (-2648923432194407 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2648923432194407 : Int) * 1099511627776 < ((-1059569372878 : Int)+1) * 2748779069440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P07AtanValue.lo))) = N3.frac (-1059569372878) 1099511627776 := root129_rdn_cert (-1059569372878 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497558138880000 : Nat) := by decide +kernel
  have hInt83 : ((-1059569372876 : Int)-1) * 5497558138880000 < (-5297846864382407 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-5297846864382407 : Int) * 1099511627776 ≤ (-1059569372876 : Int) * 5497558138880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P07AtanValue.hi))) = N3.frac (-1059569372876) 1099511627776 := root129_rup_cert (-1059569372876 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082P07.g.lo = N3.frac (-529784686439) (549755813888) := by simp only [q11EdgeEndpoint0082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-1059569372878 : Int) * 549755813888 = (-529784686439 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P07AtanValue.lo))) = q11EdgeEndpoint0082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082P07.g.hi = N3.frac (-264892343219) (274877906944) := by simp only [q11EdgeEndpoint0082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-1059569372876 : Int) * 274877906944 = (-264892343219 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P07AtanValue.hi))) = q11EdgeEndpoint0082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082P07.l.lo = N3.frac (136313729887) (549755813888) := by simp only [q11EdgeEndpoint0082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (136313729887 : Int) * 549755813888 = (136313729887 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.lo) = q11EdgeEndpoint0082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082P07.l.hi = N3.frac (272627459775) (1099511627776) := by simp only [q11EdgeEndpoint0082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (272627459775 : Int) * 1099511627776 = (272627459775 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P07LogValue.hi) = q11EdgeEndpoint0082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082P07.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082P07AtanValue.lo = q11EdgeEndpoint0082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082P07.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082P07AtanValue.hi = q11EdgeEndpoint0082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082P07_exact : edge (q11EdgeEndpoint0082X - pinnedEdge 7) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P07 := by
  rw [q11EdgeEndpoint0082P07U_exact]
  exact q11EdgeEndpoint0082P07AtU_exact

end Li2Lean.P0.Q11Data
end
