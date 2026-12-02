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

def q11EdgeEndpoint0082P08U : Rat := ((2891 : Rat) / 2500)
def q11EdgeEndpoint0082P08LogArgument : Rat := ((8357881 : Rat) / 6250000)
def q11EdgeEndpoint0082P08AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P08U_exact : q11EdgeEndpoint0082X - pinnedEdge 8 = q11EdgeEndpoint0082P08U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 32 - (40 : Int) * 625) * (2500 : Int) = (2891 : Int) * 625 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X - pinnedEdge 8) = N3.frac (2891) (2500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082P08U = N3.frac (2891) (2500) := by simp only [q11EdgeEndpoint0082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2891 : Int) * 2500 = (2891 : Int) * 2500 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X - pinnedEdge 8) = q11EdgeEndpoint0082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082P08LogArgument_exact : q11EdgeEndpoint0082P08U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082P08LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082P08U = N3.frac (2891) (2500) := by simp only [q11EdgeEndpoint0082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2891 : Int) * (2891 : Int) * (6250000 : Int) = (8357881 : Int) * 2500 * 2500 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08U * q11EdgeEndpoint0082P08U) = N3.frac (8357881) (6250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08U ^ 2) = (q11EdgeEndpoint0082P08U * q11EdgeEndpoint0082P08U) := pow_two q11EdgeEndpoint0082P08U
  have hBridge8 : (q11EdgeEndpoint0082P08U ^ 2) = N3.frac (8357881) (6250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8357881 : Int) * 1 + (0 : Int) * 6250000) * (6250000 : Int) = (8357881 : Int) * 6250000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082P08U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (8357881) (6250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082P08LogArgument = N3.frac (8357881) (6250000) := by simp only [q11EdgeEndpoint0082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8357881 : Int) * 6250000 = (8357881 : Int) * 6250000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082P08U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082P08AtanArgument_exact : q11EdgeEndpoint0082P08U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P08AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082P08U = N3.frac (2891) (2500) := by simp only [q11EdgeEndpoint0082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082P08U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082P08U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082P08AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082P08U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082P08AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082P08LogK : Int := 1
def q11EdgeEndpoint0082P08LogDown : Rat := ((735166987445 : Rat) / 1099511627776)
def q11EdgeEndpoint0082P08LogUp : Rat := ((367583493723 : Rat) / 549755813888)
def q11EdgeEndpoint0082P08LogY : Rat := ((-364344640331 : Rat) / 1834678615221)
theorem q11EdgeEndpoint0082P08LogK_exact : logRed q11EdgeEndpoint0082P08LogArgument = q11EdgeEndpoint0082P08LogK := by
  have hBridge1 : q11EdgeEndpoint0082P08LogArgument = N3.frac (8357881) (6250000) := by simp only [q11EdgeEndpoint0082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3075479 : Int) * 8357881 + (4112718 : Int) * 6250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082P08LogArgument.num = (8357881 : Int) ∧ q11EdgeEndpoint0082P08LogArgument.den = (6250000 : Nat) := N3.canonical hInt2 (-3075479) (4112718) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 22 ≤ 8357881 := by decide +kernel
  have hInt6 : (8357881 : Nat) < 2 ^ (22 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8357881 = 22 := N3.log2 hInt5 hInt6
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
  have hInt21 : (8357881 : Int) * 1 * (6250000 : Int) = (8357881 : Int) * 6250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P08LogArgument / pow2z (0 : Int)) = N3.frac (8357881) (6250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (6250000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 6250000 < (8357881 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeEndpoint0082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (22 : Int) - 22 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8357881 : Int) - (Nat.log2 6250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeEndpoint0082P08LogArgument (0) he hBridge42
theorem q11EdgeEndpoint0082P08LogDown_exact : rdn (q11EdgeEndpoint0082P08LogArgument / pow2z q11EdgeEndpoint0082P08LogK) = q11EdgeEndpoint0082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpoint0082P08LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P08LogArgument = N3.frac (8357881) (6250000) := by simp only [q11EdgeEndpoint0082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8357881 : Int) * 1 * (12500000 : Int) = (8357881 : Int) * 6250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08LogArgument / pow2z q11EdgeEndpoint0082P08LogK) = N3.frac (8357881) (12500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500000 : Nat) := by decide +kernel
  have hInt17 : (735166987445 : Int) * 12500000 ≤ (8357881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8357881 : Int) * 1099511627776 < ((735166987445 : Int)+1) * 12500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082P08LogArgument / pow2z q11EdgeEndpoint0082P08LogK)) = N3.frac (735166987445) 1099511627776 := root129_rdn_cert (735166987445 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P08LogDown = N3.frac (735166987445) (1099511627776) := by simp only [q11EdgeEndpoint0082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (735166987445 : Int) * 1099511627776 = (735166987445 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082P08LogArgument / pow2z q11EdgeEndpoint0082P08LogK)) = q11EdgeEndpoint0082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P08LogUp_exact : rup (q11EdgeEndpoint0082P08LogArgument / pow2z q11EdgeEndpoint0082P08LogK) = q11EdgeEndpoint0082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpoint0082P08LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P08LogArgument = N3.frac (8357881) (6250000) := by simp only [q11EdgeEndpoint0082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8357881 : Int) * 1 * (12500000 : Int) = (8357881 : Int) * 6250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08LogArgument / pow2z q11EdgeEndpoint0082P08LogK) = N3.frac (8357881) (12500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500000 : Nat) := by decide +kernel
  have hInt17 : ((735166987446 : Int)-1) * 12500000 < (8357881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8357881 : Int) * 1099511627776 ≤ (735166987446 : Int) * 12500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082P08LogArgument / pow2z q11EdgeEndpoint0082P08LogK)) = N3.frac (735166987446) 1099511627776 := root129_rup_cert (735166987446 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P08LogUp = N3.frac (367583493723) (549755813888) := by simp only [q11EdgeEndpoint0082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (735166987446 : Int) * 549755813888 = (367583493723 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082P08LogArgument / pow2z q11EdgeEndpoint0082P08LogK)) = q11EdgeEndpoint0082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P08LogY_exact : logCoordinate q11EdgeEndpoint0082P08LogDown = q11EdgeEndpoint0082P08LogY := by
  have hBridge1 : q11EdgeEndpoint0082P08LogDown = N3.frac (735166987445) (1099511627776) := by simp only [q11EdgeEndpoint0082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((735166987445 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364344640331 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082P08LogDown - (1 : Rat)) = N3.frac (-364344640331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((735166987445 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834678615221 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082P08LogDown + (1 : Rat)) = N3.frac (1834678615221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-364344640331 : Int) * 1099511627776 * (1834678615221 : Int) = (-364344640331 : Int) * 1099511627776 * (1834678615221 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082P08LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P08LogDown + (1 : Rat))) = N3.frac (-364344640331) (1834678615221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082P08LogDown = ((q11EdgeEndpoint0082P08LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082P08LogDown = N3.frac (-364344640331) (1834678615221) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-364344640331 : Int) * 1834678615221 = (-364344640331 : Int) * 1834678615221 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082P08LogDown = q11EdgeEndpoint0082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082P08LogH0 : Rat := ((24086393225969755458190585536512478501930957547403087425086149266586433793501583202799311619282691998292162498499516527869556 : Rat) / 23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055)
def q11EdgeEndpoint0082P08LogH1 : Rat := ((2410847597606709818490440025227182907741186966955935253541816657326116105451560129586937521322996541 : Rat) / 7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855)
def q11EdgeEndpoint0082P08LogH2 : Rat := ((431711792759574850319384145099477477312567014575423974208273464714290350496 : Rat) / 2097600041562181177956976312748192386067529033465351362669862846479553752655)
def q11EdgeEndpoint0082P08LogH3 : Rat := ((128579147160613895487526815761485986230591807385991 : Rat) / 872430260521667116065869213936371722904656243752637)
def q11EdgeEndpoint0082P08LogH4 : Rat := ((4246802776120337740863700 : Rat) / 37026501832641707901667251)
def q11EdgeEndpoint0082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P08LogP1 : Rat := ((132747016937925751789561 : Rat) / 3366045621149246172878841)
def q11EdgeEndpoint0082P08LogP2 : Rat := ((17621770505917946438946481269965189394028572721 : Rat) / 11330263123658014494361937843329502894865665503281)
def q11EdgeEndpoint0082P08LogP3 : Rat := ((2339237467825330080244174172837503118152697951698219423940632377165481 : Rat) / 38138182573857839599217751140876225201227800608460933866724779026900977321)
def q11EdgeEndpoint0082P08LogP4 : Rat := ((310526795763239637991836399497989559746555402575213519535834435224806969308534658548385343841 : Rat) / 128374862451324667849170094596979233105043219029063043564523846761386922939649488753998747021764961)
def q11EdgeEndpoint0082P08LogP5 : Rat := ((41221505816862582803376517439622550736269166210017790687754230854827260119832462284152181835765555453584830059443801 : Rat) / 432115643619918180777686320899562439833878488838648730059212228994636697248812906566511946613594597697133614944334232090201)
def q11EdgeEndpoint0082P08LogP6 : Rat := ((5472031930877862182379747208506296972687679329184572458266141083473998287518709979288224738104928862182360794422852307646909701784057961361 : Rat) / 1454520970036913786836367370764419111742768569367309967931381047740491734347274501733473450638965429691860571375291697925329233579136698824956337041)
theorem q11EdgeEndpoint0082P08LogH6_exact : hsum (q11EdgeEndpoint0082P08LogY ^ 2) 6 0 = q11EdgeEndpoint0082P08LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge8 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082P08LogH5_exact : hsum (q11EdgeEndpoint0082P08LogY ^ 2) 5 1 = q11EdgeEndpoint0082P08LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge8 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (132747016937925751789561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3366045621149246172878841 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH6)) = q11EdgeEndpoint0082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P08LogY ^ 2) 5 0 q11EdgeEndpoint0082P08LogH6 q11EdgeEndpoint0082P08LogH5 q11EdgeEndpoint0082P08LogH6_exact hBridge32
theorem q11EdgeEndpoint0082P08LogH4_exact : hsum (q11EdgeEndpoint0082P08LogY ^ 2) 4 2 = q11EdgeEndpoint0082P08LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge8 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P08LogH4 = N3.frac (4246802776120337740863700) (37026501832641707901667251) := by simp only [q11EdgeEndpoint0082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37026501832641707901667251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (132747016937925751789561 : Int) * (1 : Int) * (37026501832641707901667251 : Int) = (132747016937925751789561 : Int) * 3366045621149246172878841 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH5) = N3.frac (132747016937925751789561) (37026501832641707901667251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37026501832641707901667251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37026501832641707901667251 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37026501832641707901667251 + (132747016937925751789561 : Int) * 9) * (37026501832641707901667251 : Int) = (4246802776120337740863700 : Int) * 9 * 37026501832641707901667251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH5)) = N3.frac (4246802776120337740863700) (37026501832641707901667251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37026501832641707901667251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37026501832641707901667251 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4246802776120337740863700 : Int) * 37026501832641707901667251 = (4246802776120337740863700 : Int) * 37026501832641707901667251 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH5)) = q11EdgeEndpoint0082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P08LogY ^ 2) 4 1 q11EdgeEndpoint0082P08LogH5 q11EdgeEndpoint0082P08LogH4 q11EdgeEndpoint0082P08LogH5_exact hBridge32
theorem q11EdgeEndpoint0082P08LogH3_exact : hsum (q11EdgeEndpoint0082P08LogY ^ 2) 3 3 = q11EdgeEndpoint0082P08LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge8 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P08LogH3 = N3.frac (128579147160613895487526815761485986230591807385991) (872430260521667116065869213936371722904656243752637) := by simp only [q11EdgeEndpoint0082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P08LogH4 = N3.frac (4246802776120337740863700) (37026501832641707901667251) := by simp only [q11EdgeEndpoint0082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37026501832641707901667251 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (124632894360238159437981316276624531843522320536091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (132747016937925751789561 : Int) * (4246802776120337740863700 : Int) * (124632894360238159437981316276624531843522320536091 : Int) = (563750400053676578506499926408779198152783835700 : Int) * 3366045621149246172878841 * 37026501832641707901667251 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH4) = N3.frac (563750400053676578506499926408779198152783835700) (124632894360238159437981316276624531843522320536091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (124632894360238159437981316276624531843522320536091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (872430260521667116065869213936371722904656243752637 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 124632894360238159437981316276624531843522320536091 + (563750400053676578506499926408779198152783835700 : Int) * 7) * (872430260521667116065869213936371722904656243752637 : Int) = (128579147160613895487526815761485986230591807385991 : Int) * 7 * 124632894360238159437981316276624531843522320536091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH4)) = N3.frac (128579147160613895487526815761485986230591807385991) (872430260521667116065869213936371722904656243752637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (872430260521667116065869213936371722904656243752637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (872430260521667116065869213936371722904656243752637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128579147160613895487526815761485986230591807385991 : Int) * 872430260521667116065869213936371722904656243752637 = (128579147160613895487526815761485986230591807385991 : Int) * 872430260521667116065869213936371722904656243752637 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH4)) = q11EdgeEndpoint0082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P08LogY ^ 2) 3 2 q11EdgeEndpoint0082P08LogH4 q11EdgeEndpoint0082P08LogH3 q11EdgeEndpoint0082P08LogH4_exact hBridge32
theorem q11EdgeEndpoint0082P08LogH2_exact : hsum (q11EdgeEndpoint0082P08LogY ^ 2) 2 4 = q11EdgeEndpoint0082P08LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge8 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P08LogH2 = N3.frac (431711792759574850319384145099477477312567014575423974208273464714290350496) (2097600041562181177956976312748192386067529033465351362669862846479553752655) := by simp only [q11EdgeEndpoint0082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P08LogH3 = N3.frac (128579147160613895487526815761485986230591807385991) (872430260521667116065869213936371722904656243752637) := by simp only [q11EdgeEndpoint0082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (872430260521667116065869213936371722904656243752637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (419520008312436235591395262549638477213505806693070272533972569295910750531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (132747016937925751789561 : Int) * (128579147160613895487526815761485986230591807385991 : Int) * (419520008312436235591395262549638477213505806693070272533972569295910750531 : Int) = (2438356889427722945597776509967800019812241576470740334860179083675919993 : Int) * 3366045621149246172878841 * 872430260521667116065869213936371722904656243752637 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH3) = N3.frac (2438356889427722945597776509967800019812241576470740334860179083675919993) (419520008312436235591395262549638477213505806693070272533972569295910750531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (419520008312436235591395262549638477213505806693070272533972569295910750531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2097600041562181177956976312748192386067529033465351362669862846479553752655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 419520008312436235591395262549638477213505806693070272533972569295910750531 + (2438356889427722945597776509967800019812241576470740334860179083675919993 : Int) * 5) * (2097600041562181177956976312748192386067529033465351362669862846479553752655 : Int) = (431711792759574850319384145099477477312567014575423974208273464714290350496 : Int) * 5 * 419520008312436235591395262549638477213505806693070272533972569295910750531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH3)) = N3.frac (431711792759574850319384145099477477312567014575423974208273464714290350496) (2097600041562181177956976312748192386067529033465351362669862846479553752655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2097600041562181177956976312748192386067529033465351362669862846479553752655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2097600041562181177956976312748192386067529033465351362669862846479553752655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (431711792759574850319384145099477477312567014575423974208273464714290350496 : Int) * 2097600041562181177956976312748192386067529033465351362669862846479553752655 = (431711792759574850319384145099477477312567014575423974208273464714290350496 : Int) * 2097600041562181177956976312748192386067529033465351362669862846479553752655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH3)) = q11EdgeEndpoint0082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P08LogY ^ 2) 2 3 q11EdgeEndpoint0082P08LogH3 q11EdgeEndpoint0082P08LogH2 q11EdgeEndpoint0082P08LogH3_exact hBridge32
theorem q11EdgeEndpoint0082P08LogH1_exact : hsum (q11EdgeEndpoint0082P08LogY ^ 2) 1 5 = q11EdgeEndpoint0082P08LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge8 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P08LogH1 = N3.frac (2410847597606709818490440025227182907741186966955935253541816657326116105451560129586937521322996541) (7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855) := by simp only [q11EdgeEndpoint0082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P08LogH2 = N3.frac (431711792759574850319384145099477477312567014575423974208273464714290350496) (2097600041562181177956976312748192386067529033465351362669862846479553752655) := by simp only [q11EdgeEndpoint0082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2097600041562181177956976312748192386067529033465351362669862846479553752655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (132747016937925751789561 : Int) * (431711792759574850319384145099477477312567014575423974208273464714290350496 : Int) * (7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 : Int) = (57308452665757574588988290949230300815394618089779454858879466700689184891319502430293825923972256 : Int) * 3366045621149246172878841 * 2097600041562181177956976312748192386067529033465351362669862846479553752655 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH2) = N3.frac (57308452665757574588988290949230300815394618089779454858879466700689184891319502430293825923972256) (7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 + (57308452665757574588988290949230300815394618089779454858879466700689184891319502430293825923972256 : Int) * 3) * (7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 : Int) = (2410847597606709818490440025227182907741186966955935253541816657326116105451560129586937521322996541 : Int) * 3 * 7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH2)) = N3.frac (2410847597606709818490440025227182907741186966955935253541816657326116105451560129586937521322996541) (7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2410847597606709818490440025227182907741186966955935253541816657326116105451560129586937521322996541 : Int) * 7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 = (2410847597606709818490440025227182907741186966955935253541816657326116105451560129586937521322996541 : Int) * 7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH2)) = q11EdgeEndpoint0082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P08LogY ^ 2) 1 4 q11EdgeEndpoint0082P08LogH2 q11EdgeEndpoint0082P08LogH1 q11EdgeEndpoint0082P08LogH2_exact hBridge32
theorem q11EdgeEndpoint0082P08LogH0_exact : hsum (q11EdgeEndpoint0082P08LogY ^ 2) 0 6 = q11EdgeEndpoint0082P08LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge8 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P08LogH0 = N3.frac (24086393225969755458190585536512478501930957547403087425086149266586433793501583202799311619282691998292162498499516527869556) (23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055) := by simp only [q11EdgeEndpoint0082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P08LogH1 = N3.frac (2410847597606709818490440025227182907741186966955935253541816657326116105451560129586937521322996541) (7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855) := by simp only [q11EdgeEndpoint0082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (132747016937925751789561 : Int) * (2410847597606709818490440025227182907741186966955935253541816657326116105451560129586937521322996541 : Int) * (23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 : Int) = (320032826874255515417837887036544311067640661277407271829476671881415444816873341641154555534989124949813676561133762908501 : Int) * 3366045621149246172878841 * 7060617434822856731704355202833857820777377046598467396048811571876280761680721881469931086197072855 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH1) = N3.frac (320032826874255515417837887036544311067640661277407271829476671881415444816873341641154555534989124949813676561133762908501) (23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 + (320032826874255515417837887036544311067640661277407271829476671881415444816873341641154555534989124949813676561133762908501 : Int) * 1) * (23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 : Int) = (24086393225969755458190585536512478501930957547403087425086149266586433793501583202799311619282691998292162498499516527869556 : Int) * 1 * 23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH1)) = N3.frac (24086393225969755458190585536512478501930957547403087425086149266586433793501583202799311619282691998292162498499516527869556) (23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24086393225969755458190585536512478501930957547403087425086149266586433793501583202799311619282691998292162498499516527869556 : Int) * 23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 = (24086393225969755458190585536512478501930957547403087425086149266586433793501583202799311619282691998292162498499516527869556 : Int) * 23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P08LogY ^ 2) * q11EdgeEndpoint0082P08LogH1)) = q11EdgeEndpoint0082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P08LogY ^ 2) 0 5 q11EdgeEndpoint0082P08LogH1 q11EdgeEndpoint0082P08LogH0 q11EdgeEndpoint0082P08LogH1_exact hBridge32
theorem q11EdgeEndpoint0082P08LogP0_exact : (q11EdgeEndpoint0082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P08LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P08LogP1_exact : (q11EdgeEndpoint0082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P08LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogP1 = N3.frac (132747016937925751789561) (3366045621149246172878841) := by simp only [q11EdgeEndpoint0082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge10 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (132747016937925751789561 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1 * 3366045621149246172878841 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08LogP0 * (q11EdgeEndpoint0082P08LogY ^ 2)) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (132747016937925751789561 : Int) * 3366045621149246172878841 = (132747016937925751789561 : Int) * 3366045621149246172878841 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P08LogP0 * (q11EdgeEndpoint0082P08LogY ^ 2)) = q11EdgeEndpoint0082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P08LogY ^ 2) 0 q11EdgeEndpoint0082P08LogP0 q11EdgeEndpoint0082P08LogP1 q11EdgeEndpoint0082P08LogP0_exact hBridge19
theorem q11EdgeEndpoint0082P08LogP2_exact : (q11EdgeEndpoint0082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P08LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogP2 = N3.frac (17621770505917946438946481269965189394028572721) (11330263123658014494361937843329502894865665503281) := by simp only [q11EdgeEndpoint0082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P08LogP1 = N3.frac (132747016937925751789561) (3366045621149246172878841) := by simp only [q11EdgeEndpoint0082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge10 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge9.trans hBridge8
  have hInt11 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11330263123658014494361937843329502894865665503281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (132747016937925751789561 : Int) * (132747016937925751789561 : Int) * (11330263123658014494361937843329502894865665503281 : Int) = (17621770505917946438946481269965189394028572721 : Int) * 3366045621149246172878841 * 3366045621149246172878841 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08LogP1 * (q11EdgeEndpoint0082P08LogY ^ 2)) = N3.frac (17621770505917946438946481269965189394028572721) (11330263123658014494361937843329502894865665503281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11330263123658014494361937843329502894865665503281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11330263123658014494361937843329502894865665503281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17621770505917946438946481269965189394028572721 : Int) * 11330263123658014494361937843329502894865665503281 = (17621770505917946438946481269965189394028572721 : Int) * 11330263123658014494361937843329502894865665503281 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P08LogP1 * (q11EdgeEndpoint0082P08LogY ^ 2)) = q11EdgeEndpoint0082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P08LogY ^ 2) 1 q11EdgeEndpoint0082P08LogP1 q11EdgeEndpoint0082P08LogP2 q11EdgeEndpoint0082P08LogP1_exact hBridge19
theorem q11EdgeEndpoint0082P08LogP3_exact : (q11EdgeEndpoint0082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P08LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogP3 = N3.frac (2339237467825330080244174172837503118152697951698219423940632377165481) (38138182573857839599217751140876225201227800608460933866724779026900977321) := by simp only [q11EdgeEndpoint0082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P08LogP2 = N3.frac (17621770505917946438946481269965189394028572721) (11330263123658014494361937843329502894865665503281) := by simp only [q11EdgeEndpoint0082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge10 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge9.trans hBridge8
  have hInt11 : (11330263123658014494361937843329502894865665503281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38138182573857839599217751140876225201227800608460933866724779026900977321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17621770505917946438946481269965189394028572721 : Int) * (132747016937925751789561 : Int) * (38138182573857839599217751140876225201227800608460933866724779026900977321 : Int) = (2339237467825330080244174172837503118152697951698219423940632377165481 : Int) * 11330263123658014494361937843329502894865665503281 * 3366045621149246172878841 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08LogP2 * (q11EdgeEndpoint0082P08LogY ^ 2)) = N3.frac (2339237467825330080244174172837503118152697951698219423940632377165481) (38138182573857839599217751140876225201227800608460933866724779026900977321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38138182573857839599217751140876225201227800608460933866724779026900977321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38138182573857839599217751140876225201227800608460933866724779026900977321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2339237467825330080244174172837503118152697951698219423940632377165481 : Int) * 38138182573857839599217751140876225201227800608460933866724779026900977321 = (2339237467825330080244174172837503118152697951698219423940632377165481 : Int) * 38138182573857839599217751140876225201227800608460933866724779026900977321 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P08LogP2 * (q11EdgeEndpoint0082P08LogY ^ 2)) = q11EdgeEndpoint0082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P08LogY ^ 2) 2 q11EdgeEndpoint0082P08LogP2 q11EdgeEndpoint0082P08LogP3 q11EdgeEndpoint0082P08LogP2_exact hBridge19
theorem q11EdgeEndpoint0082P08LogP4_exact : (q11EdgeEndpoint0082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P08LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogP4 = N3.frac (310526795763239637991836399497989559746555402575213519535834435224806969308534658548385343841) (128374862451324667849170094596979233105043219029063043564523846761386922939649488753998747021764961) := by simp only [q11EdgeEndpoint0082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P08LogP3 = N3.frac (2339237467825330080244174172837503118152697951698219423940632377165481) (38138182573857839599217751140876225201227800608460933866724779026900977321) := by simp only [q11EdgeEndpoint0082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge10 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge9.trans hBridge8
  have hInt11 : (38138182573857839599217751140876225201227800608460933866724779026900977321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (128374862451324667849170094596979233105043219029063043564523846761386922939649488753998747021764961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2339237467825330080244174172837503118152697951698219423940632377165481 : Int) * (132747016937925751789561 : Int) * (128374862451324667849170094596979233105043219029063043564523846761386922939649488753998747021764961 : Int) = (310526795763239637991836399497989559746555402575213519535834435224806969308534658548385343841 : Int) * 38138182573857839599217751140876225201227800608460933866724779026900977321 * 3366045621149246172878841 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08LogP3 * (q11EdgeEndpoint0082P08LogY ^ 2)) = N3.frac (310526795763239637991836399497989559746555402575213519535834435224806969308534658548385343841) (128374862451324667849170094596979233105043219029063043564523846761386922939649488753998747021764961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128374862451324667849170094596979233105043219029063043564523846761386922939649488753998747021764961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (128374862451324667849170094596979233105043219029063043564523846761386922939649488753998747021764961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (310526795763239637991836399497989559746555402575213519535834435224806969308534658548385343841 : Int) * 128374862451324667849170094596979233105043219029063043564523846761386922939649488753998747021764961 = (310526795763239637991836399497989559746555402575213519535834435224806969308534658548385343841 : Int) * 128374862451324667849170094596979233105043219029063043564523846761386922939649488753998747021764961 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P08LogP3 * (q11EdgeEndpoint0082P08LogY ^ 2)) = q11EdgeEndpoint0082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P08LogY ^ 2) 3 q11EdgeEndpoint0082P08LogP3 q11EdgeEndpoint0082P08LogP4 q11EdgeEndpoint0082P08LogP3_exact hBridge19
theorem q11EdgeEndpoint0082P08LogP5_exact : (q11EdgeEndpoint0082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P08LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogP5 = N3.frac (41221505816862582803376517439622550736269166210017790687754230854827260119832462284152181835765555453584830059443801) (432115643619918180777686320899562439833878488838648730059212228994636697248812906566511946613594597697133614944334232090201) := by simp only [q11EdgeEndpoint0082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P08LogP4 = N3.frac (310526795763239637991836399497989559746555402575213519535834435224806969308534658548385343841) (128374862451324667849170094596979233105043219029063043564523846761386922939649488753998747021764961) := by simp only [q11EdgeEndpoint0082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge10 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge9.trans hBridge8
  have hInt11 : (128374862451324667849170094596979233105043219029063043564523846761386922939649488753998747021764961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (432115643619918180777686320899562439833878488838648730059212228994636697248812906566511946613594597697133614944334232090201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (310526795763239637991836399497989559746555402575213519535834435224806969308534658548385343841 : Int) * (132747016937925751789561 : Int) * (432115643619918180777686320899562439833878488838648730059212228994636697248812906566511946613594597697133614944334232090201 : Int) = (41221505816862582803376517439622550736269166210017790687754230854827260119832462284152181835765555453584830059443801 : Int) * 128374862451324667849170094596979233105043219029063043564523846761386922939649488753998747021764961 * 3366045621149246172878841 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08LogP4 * (q11EdgeEndpoint0082P08LogY ^ 2)) = N3.frac (41221505816862582803376517439622550736269166210017790687754230854827260119832462284152181835765555453584830059443801) (432115643619918180777686320899562439833878488838648730059212228994636697248812906566511946613594597697133614944334232090201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432115643619918180777686320899562439833878488838648730059212228994636697248812906566511946613594597697133614944334232090201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (432115643619918180777686320899562439833878488838648730059212228994636697248812906566511946613594597697133614944334232090201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41221505816862582803376517439622550736269166210017790687754230854827260119832462284152181835765555453584830059443801 : Int) * 432115643619918180777686320899562439833878488838648730059212228994636697248812906566511946613594597697133614944334232090201 = (41221505816862582803376517439622550736269166210017790687754230854827260119832462284152181835765555453584830059443801 : Int) * 432115643619918180777686320899562439833878488838648730059212228994636697248812906566511946613594597697133614944334232090201 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P08LogP4 * (q11EdgeEndpoint0082P08LogY ^ 2)) = q11EdgeEndpoint0082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P08LogY ^ 2) 4 q11EdgeEndpoint0082P08LogP4 q11EdgeEndpoint0082P08LogP5 q11EdgeEndpoint0082P08LogP4_exact hBridge19
theorem q11EdgeEndpoint0082P08LogP6_exact : (q11EdgeEndpoint0082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P08LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082P08LogP6 = N3.frac (5472031930877862182379747208506296972687679329184572458266141083473998287518709979288224738104928862182360794422852307646909701784057961361) (1454520970036913786836367370764419111742768569367309967931381047740491734347274501733473450638965429691860571375291697925329233579136698824956337041) := by simp only [q11EdgeEndpoint0082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P08LogP5 = N3.frac (41221505816862582803376517439622550736269166210017790687754230854827260119832462284152181835765555453584830059443801) (432115643619918180777686320899562439833878488838648730059212228994636697248812906566511946613594597697133614944334232090201) := by simp only [q11EdgeEndpoint0082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge10 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge9.trans hBridge8
  have hInt11 : (432115643619918180777686320899562439833878488838648730059212228994636697248812906566511946613594597697133614944334232090201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1454520970036913786836367370764419111742768569367309967931381047740491734347274501733473450638965429691860571375291697925329233579136698824956337041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41221505816862582803376517439622550736269166210017790687754230854827260119832462284152181835765555453584830059443801 : Int) * (132747016937925751789561 : Int) * (1454520970036913786836367370764419111742768569367309967931381047740491734347274501733473450638965429691860571375291697925329233579136698824956337041 : Int) = (5472031930877862182379747208506296972687679329184572458266141083473998287518709979288224738104928862182360794422852307646909701784057961361 : Int) * 432115643619918180777686320899562439833878488838648730059212228994636697248812906566511946613594597697133614944334232090201 * 3366045621149246172878841 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08LogP5 * (q11EdgeEndpoint0082P08LogY ^ 2)) = N3.frac (5472031930877862182379747208506296972687679329184572458266141083473998287518709979288224738104928862182360794422852307646909701784057961361) (1454520970036913786836367370764419111742768569367309967931381047740491734347274501733473450638965429691860571375291697925329233579136698824956337041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1454520970036913786836367370764419111742768569367309967931381047740491734347274501733473450638965429691860571375291697925329233579136698824956337041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1454520970036913786836367370764419111742768569367309967931381047740491734347274501733473450638965429691860571375291697925329233579136698824956337041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5472031930877862182379747208506296972687679329184572458266141083473998287518709979288224738104928862182360794422852307646909701784057961361 : Int) * 1454520970036913786836367370764419111742768569367309967931381047740491734347274501733473450638965429691860571375291697925329233579136698824956337041 = (5472031930877862182379747208506296972687679329184572458266141083473998287518709979288224738104928862182360794422852307646909701784057961361 : Int) * 1454520970036913786836367370764419111742768569367309967931381047740491734347274501733473450638965429691860571375291697925329233579136698824956337041 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P08LogP5 * (q11EdgeEndpoint0082P08LogY ^ 2)) = q11EdgeEndpoint0082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P08LogY ^ 2) 5 q11EdgeEndpoint0082P08LogP5 q11EdgeEndpoint0082P08LogP6 q11EdgeEndpoint0082P08LogP5_exact hBridge19
def q11EdgeEndpoint0082P08LogPositive : QI := ⟨((319543874545 : Rat) / 1099511627776), ((19971492373 : Rat) / 68719476736)⟩
theorem q11EdgeEndpoint0082P08LogPositive_exact : logPos q11EdgeEndpoint0082P08LogArgument q11EdgeEndpoint0082P08LogK = q11EdgeEndpoint0082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082P08LogArgument q11EdgeEndpoint0082P08LogK q11EdgeEndpoint0082P08LogDown q11EdgeEndpoint0082P08LogUp q11EdgeEndpoint0082P08LogY q11EdgeEndpoint0082P08LogH0 q11EdgeEndpoint0082P08LogP6 q11EdgeEndpoint0082P08LogPositive
    q11EdgeEndpoint0082P08LogDown_exact q11EdgeEndpoint0082P08LogUp_exact q11EdgeEndpoint0082P08LogY_exact q11EdgeEndpoint0082P08LogH0_exact q11EdgeEndpoint0082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P08LogDown = N3.frac (735166987445) (1099511627776) := by simp only [q11EdgeEndpoint0082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P08LogUp = N3.frac (367583493723) (549755813888) := by simp only [q11EdgeEndpoint0082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P08LogY = N3.frac (-364344640331) (1834678615221) := by simp only [q11EdgeEndpoint0082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P08LogH0 = N3.frac (24086393225969755458190585536512478501930957547403087425086149266586433793501583202799311619282691998292162498499516527869556) (23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055) := by simp only [q11EdgeEndpoint0082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082P08LogP6 = N3.frac (5472031930877862182379747208506296972687679329184572458266141083473998287518709979288224738104928862182360794422852307646909701784057961361) (1454520970036913786836367370764419111742768569367309967931381047740491734347274501733473450638965429691860571375291697925329233579136698824956337041) := by simp only [q11EdgeEndpoint0082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (735166987445 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834678615221 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-364344640331 : Int) * 1 < (0 : Int) * 1834678615221 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpoint0082P08LogY) = N3.frac (364344640331) (1834678615221) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364344640331) (1834678615221))
  have hInt18 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-364344640331 : Int) * (24086393225969755458190585536512478501930957547403087425086149266586433793501583202799311619282691998292162498499516527869556 : Int) * (43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155 : Int) = (-8775748276786985361098472995350929647879404416603007770971961961224213656617278257102986224301941620331209611772012676524023318504663036 : Int) * 1834678615221 * 23766360399095499942772747649475934190863316886125680153256672594705018348684709861158157063747702873342348821938382764961055 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogH0) = N3.frac (-8775748276786985361098472995350929647879404416603007770971961961224213656617278257102986224301941620331209611772012676524023318504663036) (43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-8775748276786985361098472995350929647879404416603007770971961961224213656617278257102986224301941620331209611772012676524023318504663036 : Int) * (43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155 : Int) = (-17551496553573970722196945990701859295758808833206015541943923922448427313234556514205972448603883240662419223544025353048046637009326072 : Int) * 1 * 43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogH0)) = N3.frac (-17551496553573970722196945990701859295758808833206015541943923922448427313234556514205972448603883240662419223544025353048046637009326072) (43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1454520970036913786836367370764419111742768569367309967931381047740491734347274501733473450638965429691860571375291697925329233579136698824956337041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2668578519117230619685509666316093136150689498807499532070216098618609466141854185155931834440665592171153989825830003844580876923479772116832230318170428701061 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (364344640331 : Int) * (5472031930877862182379747208506296972687679329184572458266141083473998287518709979288224738104928862182360794422852307646909701784057961361 : Int) * (2668578519117230619685509666316093136150689498807499532070216098618609466141854185155931834440665592171153989825830003844580876923479772116832230318170428701061 : Int) = (1993705505735442149929335722341928034262566655586816403820985680933636554056514313836868701588336976830173311376469554756746676240147066961730640250491 : Int) * 1834678615221 * 1454520970036913786836367370764419111742768569367309967931381047740491734347274501733473450638965429691860571375291697925329233579136698824956337041 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpoint0082P08LogY) * q11EdgeEndpoint0082P08LogP6) = N3.frac (1993705505735442149929335722341928034262566655586816403820985680933636554056514313836868701588336976830173311376469554756746676240147066961730640250491) (2668578519117230619685509666316093136150689498807499532070216098618609466141854185155931834440665592171153989825830003844580876923479772116832230318170428701061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1834678615221 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-364344640331 : Int) * (-364344640331 : Int) * (3366045621149246172878841 : Int) = (132747016937925751789561 : Int) * 1834678615221 * 1834678615221 := by decide +kernel
  have hBridge37 : (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) = N3.frac (132747016937925751789561) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpoint0082P08LogY ^ 2) = (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogY) := pow_two q11EdgeEndpoint0082P08LogY
  have hBridge39 : (q11EdgeEndpoint0082P08LogY ^ 2) = N3.frac (132747016937925751789561) (3366045621149246172878841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3366045621149246172878841 - (132747016937925751789561 : Int) * 1) * (3366045621149246172878841 : Int) = (3233298604211320421089280 : Int) * 1 * 3366045621149246172878841 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpoint0082P08LogY ^ 2)) = N3.frac (3233298604211320421089280) (3366045621149246172878841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2668578519117230619685509666316093136150689498807499532070216098618609466141854185155931834440665592171153989825830003844580876923479772116832230318170428701061 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3366045621149246172878841 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2563337569424905275017262230270663970086307406170481679629107511119720493955819494024546903978609067149231330104302541740217726287170975348594705972394333306880 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3233298604211320421089280 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1993705505735442149929335722341928034262566655586816403820985680933636554056514313836868701588336976830173311376469554756746676240147066961730640250491 : Int) * 3366045621149246172878841 * (2563337569424905275017262230270663970086307406170481679629107511119720493955819494024546903978609067149231330104302541740217726287170975348594705972394333306880 : Int) = (1993705505735442149929335722341928034262566655586816403820985680933636554056514313836868701588336976830173311376469554756746676240147066961730640250491 : Int) * 2668578519117230619685509666316093136150689498807499532070216098618609466141854185155931834440665592171153989825830003844580876923479772116832230318170428701061 * (3233298604211320421089280 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpoint0082P08LogY) * q11EdgeEndpoint0082P08LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P08LogY ^ 2))) = N3.frac (1993705505735442149929335722341928034262566655586816403820985680933636554056514313836868701588336976830173311376469554756746676240147066961730640250491) (2563337569424905275017262230270663970086307406170481679629107511119720493955819494024546903978609067149231330104302541740217726287170975348594705972394333306880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2563337569424905275017262230270663970086307406170481679629107511119720493955819494024546903978609067149231330104302541740217726287170975348594705972394333306880 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1993705505735442149929335722341928034262566655586816403820985680933636554056514313836868701588336976830173311376469554756746676240147066961730640250491 : Int) * (1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440 : Int) = (1993705505735442149929335722341928034262566655586816403820985680933636554056514313836868701588336976830173311376469554756746676240147066961730640250491 : Int) * 1 * 2563337569424905275017262230270663970086307406170481679629107511119720493955819494024546903978609067149231330104302541740217726287170975348594705972394333306880 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpoint0082P08LogY) * q11EdgeEndpoint0082P08LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P08LogY ^ 2)))) = N3.frac (1993705505735442149929335722341928034262566655586816403820985680933636554056514313836868701588336976830173311376469554756746676240147066961730640250491) (1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeEndpoint0082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeEndpoint0082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeEndpoint0082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpoint0082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((367583493723 : Int) * 1099511627776 - (735166987445 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeEndpoint0082P08LogUp - q11EdgeEndpoint0082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (735166987445 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (735166987445 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (735166987445 : Int) = (1 : Int) * 1099511627776 * (735166987445 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P08LogUp - q11EdgeEndpoint0082P08LogDown) / q11EdgeEndpoint0082P08LogDown) = N3.frac (1) (735166987445) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-17551496553573970722196945990701859295758808833206015541943923922448427313234556514205972448603883240662419223544025353048046637009326072 : Int) * 1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440 - (1993705505735442149929335722341928034262566655586816403820985680933636554056514313836868701588336976830173311376469554756746676240147066961730640250491 : Int) * 43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155) * (1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440 : Int) = (-515902086616346600183301744881691498877641689271841709143057795652071776598593725332497021394953039907923147735724607298969679068455277655228685672762539738747 : Int) * 43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155 * 1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P08LogY) * q11EdgeEndpoint0082P08LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P08LogY ^ 2))))) = N3.frac (-515902086616346600183301744881691498877641689271841709143057795652071776598593725332497021394953039907923147735724607298969679068455277655228685672762539738747) (1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpoint0082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (122229460211987746954787360681088636879268045719646533948378921085344338128844237042643876265459493024312559609618308150301824869497822539739356325740544000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-515902086616346600183301744881691498877641689271841709143057795652071776598593725332497021394953039907923147735724607298969679068455277655228685672762539738747 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440) * (122229460211987746954787360681088636879268045719646533948378921085344338128844237042643876265459493024312559609618308150301824869497822539739356325740544000000000000000000000 : Int) = (35522748748663089810876158687338578671587915279603557106665267233713141474246336761750932664393085200434002047164691225294542553079588356451450941625583294581910582650105973 : Int) * 1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P08LogY) * q11EdgeEndpoint0082P08LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P08LogY ^ 2))))) + ((q11EdgeEndpoint0082P08LogK : Rat) * L2.lo)) = N3.frac (35522748748663089810876158687338578671587915279603557106665267233713141474246336761750932664393085200434002047164691225294542553079588356451450941625583294581910582650105973) (122229460211987746954787360681088636879268045719646533948378921085344338128844237042643876265459493024312559609618308150301824869497822539739356325740544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (85444585647496842500575407675688799002876913539016055987636917037324016465193983134151563465953635571641044336810084724673924209572365844953156865746477776896 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-17551496553573970722196945990701859295758808833206015541943923922448427313234556514205972448603883240662419223544025353048046637009326072 : Int) * 1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440 + (1993705505735442149929335722341928034262566655586816403820985680933636554056514313836868701588336976830173311376469554756746676240147066961730640250491 : Int) * 43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155) * (85444585647496842500575407675688799002876913539016055987636917037324016465193983134151563465953635571641044336810084724673924209572365844953156865746477776896 : Int) = (-34393472175262372580827829668201336946252374716447226531294999200673360982088041147964559581414375782083279605025198969735371303664128344995636783286750615851 : Int) * 43603633185855744735938989404637789647658437335123968611343715129431584040944259614805810776985054928183503292489452796207001507395218155 * 1281668784712452637508631115135331985043153703085240839814553755559860246977909747012273451989304533574615665052151270870108863143585487674297352986197166653440 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P08LogY) * q11EdgeEndpoint0082P08LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P08LogY ^ 2))))) = N3.frac (-34393472175262372580827829668201336946252374716447226531294999200673360982088041147964559581414375782083279605025198969735371303664128344995636783286750615851) (85444585647496842500575407675688799002876913539016055987636917037324016465193983134151563465953635571641044336810084724673924209572365844953156865746477776896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (85444585647496842500575407675688799002876913539016055987636917037324016465193983134151563465953635571641044336810084724673924209572365844953156865746477776896 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (735166987445 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (38838448021589473863897912579858545001307687972280025448925871380601825665997265060977983393615288896200474698550038511215420095260166293160525848066580807680 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-34393472175262372580827829668201336946252374716447226531294999200673360982088041147964559581414375782083279605025198969735371303664128344995636783286750615851 : Int) * 735166987445 + (1 : Int) * 85444585647496842500575407675688799002876913539016055987636917037324016465193983134151563465953635571641044336810084724673924209572365844953156865746477776896) * (38838448021589473863897912579858545001307687972280025448925871380601825665997265060977983393615288896200474698550038511215420095260166293160525848066580807680 : Int) = (-15633396443248249022468707300825254511075467611366723233298054571824958398447083651835698138415726429037803367505435548795465927363288008027169114149225290981 : Int) * 85444585647496842500575407675688799002876913539016055987636917037324016465193983134151563465953635571641044336810084724673924209572365844953156865746477776896 * 735166987445 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P08LogY) * q11EdgeEndpoint0082P08LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P08LogY ^ 2))))) + ((q11EdgeEndpoint0082P08LogUp - q11EdgeEndpoint0082P08LogDown) / q11EdgeEndpoint0082P08LogDown)) = N3.frac (-15633396443248249022468707300825254511075467611366723233298054571824958398447083651835698138415726429037803367505435548795465927363288008027169114149225290981) (38838448021589473863897912579858545001307687972280025448925871380601825665997265060977983393615288896200474698550038511215420095260166293160525848066580807680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpoint0082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (38838448021589473863897912579858545001307687972280025448925871380601825665997265060977983393615288896200474698550038511215420095260166293160525848066580807680 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3703923036726901422872344263063292026644486233928682846920573366222555700874067789171026553498772515888259382109645701524297723318115834537556252295168000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-15633396443248249022468707300825254511075467611366723233298054571824958398447083651835698138415726429037803367505435548795465927363288008027169114149225290981 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 38838448021589473863897912579858545001307687972280025448925871380601825665997265060977983393615288896200474698550038511215420095260166293160525848066580807680) * (3703923036726901422872344263063292026644486233928682846920573366222555700874067789171026553498772515888259382109645701524297723318115834537556252295168000000000000000000000 : Int) = (1076446943306015081285444497936473983247495673596153748818748766100083844256105673646569404513036596610302640065604040506647345952984055795804168223298873066305426580589099 : Int) * 38838448021589473863897912579858545001307687972280025448925871380601825665997265060977983393615288896200474698550038511215420095260166293160525848066580807680 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P08LogY) * q11EdgeEndpoint0082P08LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P08LogY ^ 2))))) + ((q11EdgeEndpoint0082P08LogUp - q11EdgeEndpoint0082P08LogDown) / q11EdgeEndpoint0082P08LogDown)) + ((q11EdgeEndpoint0082P08LogK : Rat) * L2.hi)) = N3.frac (1076446943306015081285444497936473983247495673596153748818748766100083844256105673646569404513036596610302640065604040506647345952984055795804168223298873066305426580589099) (3703923036726901422872344263063292026644486233928682846920573366222555700874067789171026553498772515888259382109645701524297723318115834537556252295168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (122229460211987746954787360681088636879268045719646533948378921085344338128844237042643876265459493024312559609618308150301824869497822539739356325740544000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (319543874545 : Int) * 122229460211987746954787360681088636879268045719646533948378921085344338128844237042643876265459493024312559609618308150301824869497822539739356325740544000000000000000000000 ≤ (35522748748663089810876158687338578671587915279603557106665267233713141474246336761750932664393085200434002047164691225294542553079588356451450941625583294581910582650105973 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (35522748748663089810876158687338578671587915279603557106665267233713141474246336761750932664393085200434002047164691225294542553079588356451450941625583294581910582650105973 : Int) * 1099511627776 < ((319543874545 : Int)+1) * 122229460211987746954787360681088636879268045719646533948378921085344338128844237042643876265459493024312559609618308150301824869497822539739356325740544000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P08LogY) * q11EdgeEndpoint0082P08LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P08LogY ^ 2))))) + ((q11EdgeEndpoint0082P08LogK : Rat) * L2.lo))) = N3.frac (319543874545) 1099511627776 := root129_rdn_cert (319543874545 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3703923036726901422872344263063292026644486233928682846920573366222555700874067789171026553498772515888259382109645701524297723318115834537556252295168000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((319543877968 : Int)-1) * 3703923036726901422872344263063292026644486233928682846920573366222555700874067789171026553498772515888259382109645701524297723318115834537556252295168000000000000000000000 < (1076446943306015081285444497936473983247495673596153748818748766100083844256105673646569404513036596610302640065604040506647345952984055795804168223298873066305426580589099 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1076446943306015081285444497936473983247495673596153748818748766100083844256105673646569404513036596610302640065604040506647345952984055795804168223298873066305426580589099 : Int) * 1099511627776 ≤ (319543877968 : Int) * 3703923036726901422872344263063292026644486233928682846920573366222555700874067789171026553498772515888259382109645701524297723318115834537556252295168000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P08LogY) * q11EdgeEndpoint0082P08LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P08LogY ^ 2))))) + ((q11EdgeEndpoint0082P08LogUp - q11EdgeEndpoint0082P08LogDown) / q11EdgeEndpoint0082P08LogDown)) + ((q11EdgeEndpoint0082P08LogK : Rat) * L2.hi))) = N3.frac (319543877968) 1099511627776 := root129_rup_cert (319543877968 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpoint0082P08LogPositive.lo = N3.frac (319543874545) (1099511627776) := by simp only [q11EdgeEndpoint0082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpoint0082P08LogPositive.hi = N3.frac (19971492373) (68719476736) := by simp only [q11EdgeEndpoint0082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (319543874545 : Int) * 1099511627776 = (319543874545 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P08LogY) * q11EdgeEndpoint0082P08LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P08LogY ^ 2))))) + ((q11EdgeEndpoint0082P08LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (319543877968 : Int) * 68719476736 = (19971492373 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P08LogY * q11EdgeEndpoint0082P08LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P08LogY) * q11EdgeEndpoint0082P08LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P08LogY ^ 2))))) + ((q11EdgeEndpoint0082P08LogUp - q11EdgeEndpoint0082P08LogDown) / q11EdgeEndpoint0082P08LogDown)) + ((q11EdgeEndpoint0082P08LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpoint0082P08LogValue : QI := ⟨((319543874545 : Rat) / 1099511627776), ((19971492373 : Rat) / 68719476736)⟩
theorem q11EdgeEndpoint0082P08LogValue_exact : logI q11EdgeEndpoint0082P08LogArgument = q11EdgeEndpoint0082P08LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082P08LogArgument q11EdgeEndpoint0082P08LogK q11EdgeEndpoint0082P08LogPositive q11EdgeEndpoint0082P08LogValue q11EdgeEndpoint0082P08LogK_exact q11EdgeEndpoint0082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P08LogArgument = N3.frac (8357881) (6250000) := by simp only [q11EdgeEndpoint0082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6250000 < (8357881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P08LogPositive.lo = N3.frac (319543874545) (1099511627776) := by simp only [q11EdgeEndpoint0082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P08LogPositive.hi = N3.frac (19971492373) (68719476736) := by simp only [q11EdgeEndpoint0082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P08LogValue.lo = N3.frac (319543874545) (1099511627776) := by simp only [q11EdgeEndpoint0082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P08LogValue.hi = N3.frac (19971492373) (68719476736) := by simp only [q11EdgeEndpoint0082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (319543874545 : Int) * 1099511627776 = (319543874545 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P08LogPositive.lo = q11EdgeEndpoint0082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (19971492373 : Int) * 68719476736 = (19971492373 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P08LogPositive.hi = q11EdgeEndpoint0082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082P08AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082P08AtanArgument = q11EdgeEndpoint0082P08AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P08AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P08AtanArgument = q11EdgeEndpoint0082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P08AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082P08AtanMagnitude = q11EdgeEndpoint0082P08AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P08AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P08AtanMagnitude = q11EdgeEndpoint0082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P08AtanIndex_exact : atIdx q11EdgeEndpoint0082P08AtanReduced = q11EdgeEndpoint0082P08AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082P08AtanIndex]
theorem q11EdgeEndpoint0082P08AtanRatio_exact : (q11EdgeEndpoint0082P08AtanReduced - (q11EdgeEndpoint0082P08AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082P08AtanReduced * ((q11EdgeEndpoint0082P08AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082P08AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P08AtanReduced - ((q11EdgeEndpoint0082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P08AtanReduced * ((q11EdgeEndpoint0082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082P08AtanReduced * ((q11EdgeEndpoint0082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P08AtanReduced - ((q11EdgeEndpoint0082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P08AtanReduced * ((q11EdgeEndpoint0082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082P08AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P08AtanReduced - ((q11EdgeEndpoint0082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P08AtanReduced * ((q11EdgeEndpoint0082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082P08AtanDown_exact : rdn q11EdgeEndpoint0082P08AtanRatio = q11EdgeEndpoint0082P08AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082P08AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082P08AtanRatio) = q11EdgeEndpoint0082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082P08AtanUp_exact : rup q11EdgeEndpoint0082P08AtanRatio = q11EdgeEndpoint0082P08AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082P08AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P08AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082P08AtanRatio) = q11EdgeEndpoint0082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082P08AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082P08AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082P08AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082P08AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P08AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P08AtanH6_exact : hsum (-q11EdgeEndpoint0082P08AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082P08AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082P08AtanH5_exact : hsum (-q11EdgeEndpoint0082P08AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082P08AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH6)) = q11EdgeEndpoint0082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P08AtanDown ^ 2) 5 0 q11EdgeEndpoint0082P08AtanH6 q11EdgeEndpoint0082P08AtanH5 q11EdgeEndpoint0082P08AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082P08AtanH4_exact : hsum (-q11EdgeEndpoint0082P08AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082P08AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P08AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH5)) = q11EdgeEndpoint0082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P08AtanDown ^ 2) 4 1 q11EdgeEndpoint0082P08AtanH5 q11EdgeEndpoint0082P08AtanH4 q11EdgeEndpoint0082P08AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082P08AtanH3_exact : hsum (-q11EdgeEndpoint0082P08AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082P08AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P08AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P08AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH4)) = q11EdgeEndpoint0082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P08AtanDown ^ 2) 3 2 q11EdgeEndpoint0082P08AtanH4 q11EdgeEndpoint0082P08AtanH3 q11EdgeEndpoint0082P08AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082P08AtanH2_exact : hsum (-q11EdgeEndpoint0082P08AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082P08AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P08AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P08AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH3)) = q11EdgeEndpoint0082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P08AtanDown ^ 2) 2 3 q11EdgeEndpoint0082P08AtanH3 q11EdgeEndpoint0082P08AtanH2 q11EdgeEndpoint0082P08AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082P08AtanH1_exact : hsum (-q11EdgeEndpoint0082P08AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082P08AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P08AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P08AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH2)) = q11EdgeEndpoint0082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P08AtanDown ^ 2) 1 4 q11EdgeEndpoint0082P08AtanH2 q11EdgeEndpoint0082P08AtanH1 q11EdgeEndpoint0082P08AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082P08AtanH0_exact : hsum (-q11EdgeEndpoint0082P08AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082P08AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P08AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P08AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P08AtanDown ^ 2)) * q11EdgeEndpoint0082P08AtanH1)) = q11EdgeEndpoint0082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P08AtanDown ^ 2) 0 5 q11EdgeEndpoint0082P08AtanH1 q11EdgeEndpoint0082P08AtanH0 q11EdgeEndpoint0082P08AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082P08AtanP0_exact : (q11EdgeEndpoint0082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P08AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P08AtanP1_exact : (q11EdgeEndpoint0082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P08AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08AtanP0 * (q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P08AtanP0 * (q11EdgeEndpoint0082P08AtanDown ^ 2)) = q11EdgeEndpoint0082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P08AtanDown ^ 2) 0 q11EdgeEndpoint0082P08AtanP0 q11EdgeEndpoint0082P08AtanP1 q11EdgeEndpoint0082P08AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082P08AtanP2_exact : (q11EdgeEndpoint0082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P08AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P08AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08AtanP1 * (q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P08AtanP1 * (q11EdgeEndpoint0082P08AtanDown ^ 2)) = q11EdgeEndpoint0082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P08AtanDown ^ 2) 1 q11EdgeEndpoint0082P08AtanP1 q11EdgeEndpoint0082P08AtanP2 q11EdgeEndpoint0082P08AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082P08AtanP3_exact : (q11EdgeEndpoint0082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P08AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P08AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08AtanP2 * (q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P08AtanP2 * (q11EdgeEndpoint0082P08AtanDown ^ 2)) = q11EdgeEndpoint0082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P08AtanDown ^ 2) 2 q11EdgeEndpoint0082P08AtanP2 q11EdgeEndpoint0082P08AtanP3 q11EdgeEndpoint0082P08AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082P08AtanP4_exact : (q11EdgeEndpoint0082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P08AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P08AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08AtanP3 * (q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P08AtanP3 * (q11EdgeEndpoint0082P08AtanDown ^ 2)) = q11EdgeEndpoint0082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P08AtanDown ^ 2) 3 q11EdgeEndpoint0082P08AtanP3 q11EdgeEndpoint0082P08AtanP4 q11EdgeEndpoint0082P08AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082P08AtanP5_exact : (q11EdgeEndpoint0082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P08AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P08AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08AtanP4 * (q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P08AtanP4 * (q11EdgeEndpoint0082P08AtanDown ^ 2)) = q11EdgeEndpoint0082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P08AtanDown ^ 2) 4 q11EdgeEndpoint0082P08AtanP4 q11EdgeEndpoint0082P08AtanP5 q11EdgeEndpoint0082P08AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082P08AtanP6_exact : (q11EdgeEndpoint0082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P08AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082P08AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P08AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanDown) := pow_two q11EdgeEndpoint0082P08AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P08AtanP5 * (q11EdgeEndpoint0082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P08AtanP5 * (q11EdgeEndpoint0082P08AtanDown ^ 2)) = q11EdgeEndpoint0082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P08AtanDown ^ 2) 5 q11EdgeEndpoint0082P08AtanP5 q11EdgeEndpoint0082P08AtanP6 q11EdgeEndpoint0082P08AtanP5_exact hBridge19
def q11EdgeEndpoint0082P08AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P08AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P08AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P08AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082P08AtanSeries_exact : atser q11EdgeEndpoint0082P08AtanRatio = q11EdgeEndpoint0082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082P08AtanRatio q11EdgeEndpoint0082P08AtanDown q11EdgeEndpoint0082P08AtanUp q11EdgeEndpoint0082P08AtanH0 q11EdgeEndpoint0082P08AtanP6 q11EdgeEndpoint0082P08AtanSeries
    q11EdgeEndpoint0082P08AtanDown_exact q11EdgeEndpoint0082P08AtanUp_exact q11EdgeEndpoint0082P08AtanH0_exact q11EdgeEndpoint0082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P08AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P08AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P08AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanH0) - ((q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanH0) + ((q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082P08AtanUp - q11EdgeEndpoint0082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanH0) + ((q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P08AtanUp - q11EdgeEndpoint0082P08AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082P08AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082P08AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanH0) - ((q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanH0) + ((q11EdgeEndpoint0082P08AtanDown * q11EdgeEndpoint0082P08AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P08AtanUp - q11EdgeEndpoint0082P08AtanDown)) = q11EdgeEndpoint0082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082P08AtanShifted_exact : atanS q11EdgeEndpoint0082P08AtanReduced = q11EdgeEndpoint0082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082P08AtanReduced q11EdgeEndpoint0082P08AtanRatio q11EdgeEndpoint0082P08AtanIndex q11EdgeEndpoint0082P08AtanSeries q11EdgeEndpoint0082P08AtanShifted
    q11EdgeEndpoint0082P08AtanIndex_exact q11EdgeEndpoint0082P08AtanRatio_exact q11EdgeEndpoint0082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P08AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P08AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082P08AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082P08AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082P08AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082P08AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082P08AtanSeries.lo) = q11EdgeEndpoint0082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082P08AtanSeries.hi) = q11EdgeEndpoint0082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082P08AtanPositive_exact : atanP q11EdgeEndpoint0082P08AtanMagnitude = q11EdgeEndpoint0082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082P08AtanMagnitude q11EdgeEndpoint0082P08AtanReduced q11EdgeEndpoint0082P08AtanShifted q11EdgeEndpoint0082P08AtanPositive
    q11EdgeEndpoint0082P08AtanReduced_exact q11EdgeEndpoint0082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P08AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P08AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P08AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P08AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P08AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P08AtanShifted.lo = q11EdgeEndpoint0082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P08AtanShifted.hi = q11EdgeEndpoint0082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082P08AtanValue_exact : atanI q11EdgeEndpoint0082P08AtanArgument = q11EdgeEndpoint0082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082P08AtanArgument q11EdgeEndpoint0082P08AtanMagnitude q11EdgeEndpoint0082P08AtanPositive q11EdgeEndpoint0082P08AtanValue
    q11EdgeEndpoint0082P08AtanMagnitude_exact q11EdgeEndpoint0082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P08AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P08AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P08AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082P08AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082P08AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082P08AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082P08AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082P08AtanPositive.lo) = q11EdgeEndpoint0082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082P08AtanPositive.hi) = q11EdgeEndpoint0082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082P08 : EV := ⟨⟨((-1086714978099 : Rat) / 1099511627776), ((-1086714976119 : Rat) / 1099511627776)⟩, ⟨((319543874545 : Rat) / 2199023255552), ((19971492373 : Rat) / 137438953472)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082P08AtU_exact : edge q11EdgeEndpoint0082P08U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P08 := by
  refine q11Edge082_exact q11EdgeEndpoint0082P08U q11EdgeEndpoint0082Y q11EdgeEndpoint0082P08LogArgument q11EdgeEndpoint0082P08AtanArgument q11EdgeEndpoint0082P08LogValue q11EdgeEndpoint0082P08AtanValue q11EdgeEndpoint0082P08
    q11EdgeEndpoint0082P08LogArgument_exact q11EdgeEndpoint0082P08AtanArgument_exact q11EdgeEndpoint0082P08LogValue_exact q11EdgeEndpoint0082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P08U = N3.frac (2891) (2500) := by simp only [q11EdgeEndpoint0082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 2500 ≤ (2891 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082P08LogValue.lo = N3.frac (319543874545) (1099511627776) := by simp only [q11EdgeEndpoint0082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082P08LogValue.hi = N3.frac (19971492373) (68719476736) := by simp only [q11EdgeEndpoint0082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (319543874545 : Int) * (2199023255552 : Int) = (319543874545 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.lo) = N3.frac (319543874545) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (19971492373 : Int) * (137438953472 : Int) = (19971492373 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.hi) = N3.frac (19971492373) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082P08AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082P08AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((319543874545 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879479381007 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879479381007) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2891 : Int) * (-1879479381007 : Int) * (5497558138880000 : Int) = (-5433574890491237 : Int) * 2500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5433574890491237) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P08AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5433574890491237 : Int) * 1 + (0 : Int) * 5497558138880000) * (5497558138880000 : Int) = (-5433574890491237 : Int) * 5497558138880000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P08AtanValue.lo)) = N3.frac (-5433574890491237) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((19971492373 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-117467461099 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.hi) - (1 : Rat)) = N3.frac (-117467461099) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (343597383680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2891 : Int) * (-117467461099 : Int) * (343597383680000 : Int) = (-339598430037209 : Int) * 2500 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.hi) - (1 : Rat))) = N3.frac (-339598430037209) (343597383680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P08AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343597383680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (343597383680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-339598430037209 : Int) * 1 + (0 : Int) * 343597383680000) * (343597383680000 : Int) = (-339598430037209 : Int) * 343597383680000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P08AtanValue.hi)) = N3.frac (-339598430037209) (343597383680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497558138880000 : Nat) := by decide +kernel
  have hInt79 : (-1086714978099 : Int) * 5497558138880000 ≤ (-5433574890491237 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-5433574890491237 : Int) * 1099511627776 < ((-1086714978099 : Int)+1) * 5497558138880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P08AtanValue.lo))) = N3.frac (-1086714978099) 1099511627776 := root129_rdn_cert (-1086714978099 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343597383680000 : Nat) := by decide +kernel
  have hInt83 : ((-1086714976119 : Int)-1) * 343597383680000 < (-339598430037209 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-339598430037209 : Int) * 1099511627776 ≤ (-1086714976119 : Int) * 343597383680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P08AtanValue.hi))) = N3.frac (-1086714976119) 1099511627776 := root129_rup_cert (-1086714976119 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082P08.g.lo = N3.frac (-1086714978099) (1099511627776) := by simp only [q11EdgeEndpoint0082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-1086714978099 : Int) * 1099511627776 = (-1086714978099 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P08AtanValue.lo))) = q11EdgeEndpoint0082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082P08.g.hi = N3.frac (-1086714976119) (1099511627776) := by simp only [q11EdgeEndpoint0082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-1086714976119 : Int) * 1099511627776 = (-1086714976119 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P08AtanValue.hi))) = q11EdgeEndpoint0082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082P08.l.lo = N3.frac (319543874545) (2199023255552) := by simp only [q11EdgeEndpoint0082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (319543874545 : Int) * 2199023255552 = (319543874545 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.lo) = q11EdgeEndpoint0082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082P08.l.hi = N3.frac (19971492373) (137438953472) := by simp only [q11EdgeEndpoint0082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (19971492373 : Int) * 137438953472 = (19971492373 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P08LogValue.hi) = q11EdgeEndpoint0082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082P08.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082P08AtanValue.lo = q11EdgeEndpoint0082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082P08.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082P08AtanValue.hi = q11EdgeEndpoint0082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082P08_exact : edge (q11EdgeEndpoint0082X - pinnedEdge 8) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P08 := by
  rw [q11EdgeEndpoint0082P08U_exact]
  exact q11EdgeEndpoint0082P08AtU_exact

end Li2Lean.P0.Q11Data
end
