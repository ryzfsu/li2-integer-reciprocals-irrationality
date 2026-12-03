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

def q11EdgeEndpoint0082P04U : Rat := ((4141 : Rat) / 2500)
def q11EdgeEndpoint0082P04LogArgument : Rat := ((17147881 : Rat) / 6250000)
def q11EdgeEndpoint0082P04AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P04U_exact : q11EdgeEndpoint0082X - pinnedEdge 4 = q11EdgeEndpoint0082P04U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 32 - (24 : Int) * 625) * (2500 : Int) = (4141 : Int) * 625 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X - pinnedEdge 4) = N3.frac (4141) (2500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082P04U = N3.frac (4141) (2500) := by simp only [q11EdgeEndpoint0082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4141 : Int) * 2500 = (4141 : Int) * 2500 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X - pinnedEdge 4) = q11EdgeEndpoint0082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082P04LogArgument_exact : q11EdgeEndpoint0082P04U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082P04LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082P04U = N3.frac (4141) (2500) := by simp only [q11EdgeEndpoint0082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4141 : Int) * (4141 : Int) * (6250000 : Int) = (17147881 : Int) * 2500 * 2500 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04U * q11EdgeEndpoint0082P04U) = N3.frac (17147881) (6250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04U ^ 2) = (q11EdgeEndpoint0082P04U * q11EdgeEndpoint0082P04U) := pow_two q11EdgeEndpoint0082P04U
  have hBridge8 : (q11EdgeEndpoint0082P04U ^ 2) = N3.frac (17147881) (6250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((17147881 : Int) * 1 + (0 : Int) * 6250000) * (6250000 : Int) = (17147881 : Int) * 6250000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082P04U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (17147881) (6250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082P04LogArgument = N3.frac (17147881) (6250000) := by simp only [q11EdgeEndpoint0082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17147881 : Int) * 6250000 = (17147881 : Int) * 6250000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082P04U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082P04AtanArgument_exact : q11EdgeEndpoint0082P04U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P04AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082P04U = N3.frac (4141) (2500) := by simp only [q11EdgeEndpoint0082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082P04U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082P04U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082P04AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082P04U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082P04AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082P04LogK : Int := 2
def q11EdgeEndpoint0082P04LogDown : Rat := ((23567868189 : Rat) / 34359738368)
def q11EdgeEndpoint0082P04LogUp : Rat := ((754171782049 : Rat) / 1099511627776)
def q11EdgeEndpoint0082P04LogY : Rat := ((-10791870179 : Rat) / 57927606557)
theorem q11EdgeEndpoint0082P04LogK_exact : logRed q11EdgeEndpoint0082P04LogArgument = q11EdgeEndpoint0082P04LogK := by
  have hBridge1 : q11EdgeEndpoint0082P04LogArgument = N3.frac (17147881) (6250000) := by simp only [q11EdgeEndpoint0082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1965479 : Int) * 17147881 + (5392608 : Int) * 6250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082P04LogArgument.num = (17147881 : Int) ∧ q11EdgeEndpoint0082P04LogArgument.den = (6250000 : Nat) := N3.canonical hInt2 (-1965479) (5392608) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 24 ≤ 17147881 := by decide +kernel
  have hInt6 : (17147881 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 17147881 = 24 := N3.log2 hInt5 hInt6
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
  have hInt21 : (17147881 : Int) * 1 * (25000000 : Int) = (17147881 : Int) * 6250000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P04LogArgument / pow2z (2 : Int)) = N3.frac (17147881) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (17147881 : Int) * 3 ≤ (4 : Int) * 25000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (25000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 25000000 ≤ (17147881 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (24 : Int) - 22 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17147881 : Int) - (Nat.log2 6250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082P04LogDown_exact : rdn (q11EdgeEndpoint0082P04LogArgument / pow2z q11EdgeEndpoint0082P04LogK) = q11EdgeEndpoint0082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeEndpoint0082P04LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P04LogArgument = N3.frac (17147881) (6250000) := by simp only [q11EdgeEndpoint0082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17147881 : Int) * 1 * (25000000 : Int) = (17147881 : Int) * 6250000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04LogArgument / pow2z q11EdgeEndpoint0082P04LogK) = N3.frac (17147881) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000000 : Nat) := by decide +kernel
  have hInt17 : (754171782048 : Int) * 25000000 ≤ (17147881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (17147881 : Int) * 1099511627776 < ((754171782048 : Int)+1) * 25000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082P04LogArgument / pow2z q11EdgeEndpoint0082P04LogK)) = N3.frac (754171782048) 1099511627776 := root129_rdn_cert (754171782048 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P04LogDown = N3.frac (23567868189) (34359738368) := by simp only [q11EdgeEndpoint0082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (754171782048 : Int) * 34359738368 = (23567868189 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082P04LogArgument / pow2z q11EdgeEndpoint0082P04LogK)) = q11EdgeEndpoint0082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P04LogUp_exact : rup (q11EdgeEndpoint0082P04LogArgument / pow2z q11EdgeEndpoint0082P04LogK) = q11EdgeEndpoint0082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeEndpoint0082P04LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P04LogArgument = N3.frac (17147881) (6250000) := by simp only [q11EdgeEndpoint0082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17147881 : Int) * 1 * (25000000 : Int) = (17147881 : Int) * 6250000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04LogArgument / pow2z q11EdgeEndpoint0082P04LogK) = N3.frac (17147881) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000000 : Nat) := by decide +kernel
  have hInt17 : ((754171782049 : Int)-1) * 25000000 < (17147881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (17147881 : Int) * 1099511627776 ≤ (754171782049 : Int) * 25000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082P04LogArgument / pow2z q11EdgeEndpoint0082P04LogK)) = N3.frac (754171782049) 1099511627776 := root129_rup_cert (754171782049 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P04LogUp = N3.frac (754171782049) (1099511627776) := by simp only [q11EdgeEndpoint0082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (754171782049 : Int) * 1099511627776 = (754171782049 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082P04LogArgument / pow2z q11EdgeEndpoint0082P04LogK)) = q11EdgeEndpoint0082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P04LogY_exact : logCoordinate q11EdgeEndpoint0082P04LogDown = q11EdgeEndpoint0082P04LogY := by
  have hBridge1 : q11EdgeEndpoint0082P04LogDown = N3.frac (23567868189) (34359738368) := by simp only [q11EdgeEndpoint0082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((23567868189 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-10791870179 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082P04LogDown - (1 : Rat)) = N3.frac (-10791870179) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((23567868189 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (57927606557 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082P04LogDown + (1 : Rat)) = N3.frac (57927606557) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-10791870179 : Int) * 34359738368 * (57927606557 : Int) = (-10791870179 : Int) * 34359738368 * (57927606557 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082P04LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P04LogDown + (1 : Rat))) = N3.frac (-10791870179) (57927606557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082P04LogDown = ((q11EdgeEndpoint0082P04LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082P04LogDown = N3.frac (-10791870179) (57927606557) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-10791870179 : Int) * 57927606557 = (-10791870179 : Int) * 57927606557 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082P04LogDown = q11EdgeEndpoint0082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082P04LogH0 : Rat := ((1491628641925281387258078975509011300887071517258935004293930563247636470603835753458855320175959099922264793932 : Rat) / 1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785)
def q11EdgeEndpoint0082P04LogH1 : Rat := ((149569622804285654205245237656400974239764553240500215194503739223530547581197565529238467 : Rat) / 439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465)
def q11EdgeEndpoint0082P04LogH2 : Rat := ((26851813089734229953547633375547417476994858241013234350770421672032 : Rat) / 130923240945734067955493030623930990260105162530518916169706084162785)
def q11EdgeEndpoint0082P04LogH3 : Rat := ((1145696960870904216918844421468537195564664095 : Rat) / 7803250945684469052670044284814807570711882693)
def q11EdgeEndpoint0082P04LogH4 : Rat := ((37959863773291988765108 : Rat) / 332205152540836350030651)
def q11EdgeEndpoint0082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P04LogP1 : Rat := ((116464461960389492041 : Rat) / 3355607601422589394249)
def q11EdgeEndpoint0082P04LogP2 : Rat := ((13563970899723011003585686224770002345681 : Rat) / 11260102374725063568066441969429736754274001)
def q11EdgeEndpoint0082P04LogP3 : Rat := ((1579720572882620648273564298815673995183746847763954080224921 : Rat) / 37784485121423973435928724566791050580116930023237782444359620249)
def q11EdgeEndpoint0082P04LogP4 : Rat := ((183981306568532668626108810122756950748929158708849682765304998809442242219353761 : Rat) / 126789905489289015884697424797155268432835224861167742902787077261869891116740584548001)
def q11EdgeEndpoint0082P04LogP5 : Rat := ((21427283880273630372823959474841049607167047580475763490367854429342592475746824302761064026072916201 : Rat) / 425457170643509915146107023414863725504097315110109477036316702140572233978295842686530294723014912053846249)
def q11EdgeEndpoint0082P04LogP6 : Rat := ((2495517088388595175478470821966597793929936684863907337315967425465884528661873778231329337830644405840479031305949456241 : Rat) / 1427667315891109620604276033895220451036138228410835409645127717383008409758825780748738052863534862562819307353567543835490822001)
theorem q11EdgeEndpoint0082P04LogH6_exact : hsum (q11EdgeEndpoint0082P04LogY ^ 2) 6 0 = q11EdgeEndpoint0082P04LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge8 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082P04LogH5_exact : hsum (q11EdgeEndpoint0082P04LogY ^ 2) 5 1 = q11EdgeEndpoint0082P04LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge8 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116464461960389492041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3355607601422589394249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH6)) = q11EdgeEndpoint0082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P04LogY ^ 2) 5 0 q11EdgeEndpoint0082P04LogH6 q11EdgeEndpoint0082P04LogH5 q11EdgeEndpoint0082P04LogH6_exact hBridge32
theorem q11EdgeEndpoint0082P04LogH4_exact : hsum (q11EdgeEndpoint0082P04LogY ^ 2) 4 2 = q11EdgeEndpoint0082P04LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge8 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P04LogH4 = N3.frac (37959863773291988765108) (332205152540836350030651) := by simp only [q11EdgeEndpoint0082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (36911683615648483336739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116464461960389492041 : Int) * (1 : Int) * (36911683615648483336739 : Int) = (116464461960389492041 : Int) * 3355607601422589394249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH5) = N3.frac (116464461960389492041) (36911683615648483336739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36911683615648483336739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (332205152540836350030651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 36911683615648483336739 + (116464461960389492041 : Int) * 9) * (332205152540836350030651 : Int) = (37959863773291988765108 : Int) * 9 * 36911683615648483336739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH5)) = N3.frac (37959863773291988765108) (332205152540836350030651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332205152540836350030651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (332205152540836350030651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37959863773291988765108 : Int) * 332205152540836350030651 = (37959863773291988765108 : Int) * 332205152540836350030651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH5)) = q11EdgeEndpoint0082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P04LogY ^ 2) 4 1 q11EdgeEndpoint0082P04LogH5 q11EdgeEndpoint0082P04LogH4 q11EdgeEndpoint0082P04LogH5_exact hBridge32
theorem q11EdgeEndpoint0082P04LogH3_exact : hsum (q11EdgeEndpoint0082P04LogY ^ 2) 3 3 = q11EdgeEndpoint0082P04LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge8 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P04LogH3 = N3.frac (1145696960870904216918844421468537195564664095) (7803250945684469052670044284814807570711882693) := by simp only [q11EdgeEndpoint0082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P04LogH4 = N3.frac (37959863773291988765108) (332205152540836350030651) := by simp only [q11EdgeEndpoint0082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (332205152540836350030651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1114750135097781293238577754973543938673126099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116464461960389492041 : Int) * (37959863773291988765108 : Int) * (1114750135097781293238577754973543938673126099 : Int) = (4420975110446131954323809499284750984505428 : Int) * 3355607601422589394249 * 332205152540836350030651 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH4) = N3.frac (4420975110446131954323809499284750984505428) (1114750135097781293238577754973543938673126099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1114750135097781293238577754973543938673126099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7803250945684469052670044284814807570711882693 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1114750135097781293238577754973543938673126099 + (4420975110446131954323809499284750984505428 : Int) * 7) * (7803250945684469052670044284814807570711882693 : Int) = (1145696960870904216918844421468537195564664095 : Int) * 7 * 1114750135097781293238577754973543938673126099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH4)) = N3.frac (1145696960870904216918844421468537195564664095) (7803250945684469052670044284814807570711882693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7803250945684469052670044284814807570711882693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7803250945684469052670044284814807570711882693 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1145696960870904216918844421468537195564664095 : Int) * 7803250945684469052670044284814807570711882693 = (1145696960870904216918844421468537195564664095 : Int) * 7803250945684469052670044284814807570711882693 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH4)) = q11EdgeEndpoint0082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P04LogY ^ 2) 3 2 q11EdgeEndpoint0082P04LogH4 q11EdgeEndpoint0082P04LogH3 q11EdgeEndpoint0082P04LogH4_exact hBridge32
theorem q11EdgeEndpoint0082P04LogH2_exact : hsum (q11EdgeEndpoint0082P04LogY ^ 2) 2 4 = q11EdgeEndpoint0082P04LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge8 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P04LogH2 = N3.frac (26851813089734229953547633375547417476994858241013234350770421672032) (130923240945734067955493030623930990260105162530518916169706084162785) := by simp only [q11EdgeEndpoint0082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P04LogH3 = N3.frac (1145696960870904216918844421468537195564664095) (7803250945684469052670044284814807570711882693) := by simp only [q11EdgeEndpoint0082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7803250945684469052670044284814807570711882693 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26184648189146813591098606124786198052021032506103783233941216832557 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116464461960389492041 : Int) * (1145696960870904216918844421468537195564664095 : Int) * (26184648189146813591098606124786198052021032506103783233941216832557 : Int) = (133432980117483272489805450152243884994765146981890223365840967895 : Int) * 3355607601422589394249 * 7803250945684469052670044284814807570711882693 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH3) = N3.frac (133432980117483272489805450152243884994765146981890223365840967895) (26184648189146813591098606124786198052021032506103783233941216832557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26184648189146813591098606124786198052021032506103783233941216832557 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (130923240945734067955493030623930990260105162530518916169706084162785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 26184648189146813591098606124786198052021032506103783233941216832557 + (133432980117483272489805450152243884994765146981890223365840967895 : Int) * 5) * (130923240945734067955493030623930990260105162530518916169706084162785 : Int) = (26851813089734229953547633375547417476994858241013234350770421672032 : Int) * 5 * 26184648189146813591098606124786198052021032506103783233941216832557 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH3)) = N3.frac (26851813089734229953547633375547417476994858241013234350770421672032) (130923240945734067955493030623930990260105162530518916169706084162785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130923240945734067955493030623930990260105162530518916169706084162785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (130923240945734067955493030623930990260105162530518916169706084162785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26851813089734229953547633375547417476994858241013234350770421672032 : Int) * 130923240945734067955493030623930990260105162530518916169706084162785 = (26851813089734229953547633375547417476994858241013234350770421672032 : Int) * 130923240945734067955493030623930990260105162530518916169706084162785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH3)) = q11EdgeEndpoint0082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P04LogY ^ 2) 2 3 q11EdgeEndpoint0082P04LogH3 q11EdgeEndpoint0082P04LogH2 q11EdgeEndpoint0082P04LogH3_exact hBridge32
theorem q11EdgeEndpoint0082P04LogH1_exact : hsum (q11EdgeEndpoint0082P04LogY ^ 2) 1 5 = q11EdgeEndpoint0082P04LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge8 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P04LogH1 = N3.frac (149569622804285654205245237656400974239764553240500215194503739223530547581197565529238467) (439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465) := by simp only [q11EdgeEndpoint0082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P04LogH2 = N3.frac (26851813089734229953547633375547417476994858241013234350770421672032) (130923240945734067955493030623930990260105162530518916169706084162785) := by simp only [q11EdgeEndpoint0082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (130923240945734067955493030623930990260105162530518916169706084162785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116464461960389492041 : Int) * (26851813089734229953547633375547417476994858241013234350770421672032 : Int) * (439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 : Int) = (3127281964156840858419712015686639199839868525851472141784664986070823341362190376297312 : Int) * 3355607601422589394249 * 130923240945734067955493030623930990260105162530518916169706084162785 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH2) = N3.frac (3127281964156840858419712015686639199839868525851472141784664986070823341362190376297312) (439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 + (3127281964156840858419712015686639199839868525851472141784664986070823341362190376297312 : Int) * 3) * (439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 : Int) = (149569622804285654205245237656400974239764553240500215194503739223530547581197565529238467 : Int) * 3 * 439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH2)) = N3.frac (149569622804285654205245237656400974239764553240500215194503739223530547581197565529238467) (439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (149569622804285654205245237656400974239764553240500215194503739223530547581197565529238467 : Int) * 439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 = (149569622804285654205245237656400974239764553240500215194503739223530547581197565529238467 : Int) * 439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH2)) = q11EdgeEndpoint0082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P04LogY ^ 2) 1 4 q11EdgeEndpoint0082P04LogH2 q11EdgeEndpoint0082P04LogH1 q11EdgeEndpoint0082P04LogH2_exact hBridge32
theorem q11EdgeEndpoint0082P04LogH0_exact : hsum (q11EdgeEndpoint0082P04LogY ^ 2) 0 6 = q11EdgeEndpoint0082P04LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge8 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P04LogH0 = N3.frac (1491628641925281387258078975509011300887071517258935004293930563247636470603835753458855320175959099922264793932) (1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785) := by simp only [q11EdgeEndpoint0082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P04LogH1 = N3.frac (149569622804285654205245237656400974239764553240500215194503739223530547581197565529238467) (439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465) := by simp only [q11EdgeEndpoint0082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116464461960389492041 : Int) * (149569622804285654205245237656400974239764553240500215194503739223530547581197565529238467 : Int) * (1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 : Int) = (17419545645519531276818139376508492015374320402405666363093190330553679869040658550027848960712429655687541147 : Int) * 3355607601422589394249 * 439327022520386440040476576922143005119774054143946229158157222712379172719506125458823465 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH1) = N3.frac (17419545645519531276818139376508492015374320402405666363093190330553679869040658550027848960712429655687541147) (1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 + (17419545645519531276818139376508492015374320402405666363093190330553679869040658550027848960712429655687541147 : Int) * 1) * (1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 : Int) = (1491628641925281387258078975509011300887071517258935004293930563247636470603835753458855320175959099922264793932 : Int) * 1 * 1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH1)) = N3.frac (1491628641925281387258078975509011300887071517258935004293930563247636470603835753458855320175959099922264793932) (1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1491628641925281387258078975509011300887071517258935004293930563247636470603835753458855320175959099922264793932 : Int) * 1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 = (1491628641925281387258078975509011300887071517258935004293930563247636470603835753458855320175959099922264793932 : Int) * 1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P04LogY ^ 2) * q11EdgeEndpoint0082P04LogH1)) = q11EdgeEndpoint0082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P04LogY ^ 2) 0 5 q11EdgeEndpoint0082P04LogH1 q11EdgeEndpoint0082P04LogH0 q11EdgeEndpoint0082P04LogH1_exact hBridge32
theorem q11EdgeEndpoint0082P04LogP0_exact : (q11EdgeEndpoint0082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P04LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P04LogP1_exact : (q11EdgeEndpoint0082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P04LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogP1 = N3.frac (116464461960389492041) (3355607601422589394249) := by simp only [q11EdgeEndpoint0082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge10 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (116464461960389492041 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 1 * 3355607601422589394249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04LogP0 * (q11EdgeEndpoint0082P04LogY ^ 2)) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (116464461960389492041 : Int) * 3355607601422589394249 = (116464461960389492041 : Int) * 3355607601422589394249 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P04LogP0 * (q11EdgeEndpoint0082P04LogY ^ 2)) = q11EdgeEndpoint0082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P04LogY ^ 2) 0 q11EdgeEndpoint0082P04LogP0 q11EdgeEndpoint0082P04LogP1 q11EdgeEndpoint0082P04LogP0_exact hBridge19
theorem q11EdgeEndpoint0082P04LogP2_exact : (q11EdgeEndpoint0082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P04LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogP2 = N3.frac (13563970899723011003585686224770002345681) (11260102374725063568066441969429736754274001) := by simp only [q11EdgeEndpoint0082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P04LogP1 = N3.frac (116464461960389492041) (3355607601422589394249) := by simp only [q11EdgeEndpoint0082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge10 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge9.trans hBridge8
  have hInt11 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11260102374725063568066441969429736754274001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (116464461960389492041 : Int) * (116464461960389492041 : Int) * (11260102374725063568066441969429736754274001 : Int) = (13563970899723011003585686224770002345681 : Int) * 3355607601422589394249 * 3355607601422589394249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04LogP1 * (q11EdgeEndpoint0082P04LogY ^ 2)) = N3.frac (13563970899723011003585686224770002345681) (11260102374725063568066441969429736754274001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11260102374725063568066441969429736754274001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11260102374725063568066441969429736754274001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13563970899723011003585686224770002345681 : Int) * 11260102374725063568066441969429736754274001 = (13563970899723011003585686224770002345681 : Int) * 11260102374725063568066441969429736754274001 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P04LogP1 * (q11EdgeEndpoint0082P04LogY ^ 2)) = q11EdgeEndpoint0082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P04LogY ^ 2) 1 q11EdgeEndpoint0082P04LogP1 q11EdgeEndpoint0082P04LogP2 q11EdgeEndpoint0082P04LogP1_exact hBridge19
theorem q11EdgeEndpoint0082P04LogP3_exact : (q11EdgeEndpoint0082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P04LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogP3 = N3.frac (1579720572882620648273564298815673995183746847763954080224921) (37784485121423973435928724566791050580116930023237782444359620249) := by simp only [q11EdgeEndpoint0082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P04LogP2 = N3.frac (13563970899723011003585686224770002345681) (11260102374725063568066441969429736754274001) := by simp only [q11EdgeEndpoint0082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge10 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge9.trans hBridge8
  have hInt11 : (11260102374725063568066441969429736754274001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37784485121423973435928724566791050580116930023237782444359620249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13563970899723011003585686224770002345681 : Int) * (116464461960389492041 : Int) * (37784485121423973435928724566791050580116930023237782444359620249 : Int) = (1579720572882620648273564298815673995183746847763954080224921 : Int) * 11260102374725063568066441969429736754274001 * 3355607601422589394249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04LogP2 * (q11EdgeEndpoint0082P04LogY ^ 2)) = N3.frac (1579720572882620648273564298815673995183746847763954080224921) (37784485121423973435928724566791050580116930023237782444359620249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37784485121423973435928724566791050580116930023237782444359620249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37784485121423973435928724566791050580116930023237782444359620249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1579720572882620648273564298815673995183746847763954080224921 : Int) * 37784485121423973435928724566791050580116930023237782444359620249 = (1579720572882620648273564298815673995183746847763954080224921 : Int) * 37784485121423973435928724566791050580116930023237782444359620249 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P04LogP2 * (q11EdgeEndpoint0082P04LogY ^ 2)) = q11EdgeEndpoint0082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P04LogY ^ 2) 2 q11EdgeEndpoint0082P04LogP2 q11EdgeEndpoint0082P04LogP3 q11EdgeEndpoint0082P04LogP2_exact hBridge19
theorem q11EdgeEndpoint0082P04LogP4_exact : (q11EdgeEndpoint0082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P04LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogP4 = N3.frac (183981306568532668626108810122756950748929158708849682765304998809442242219353761) (126789905489289015884697424797155268432835224861167742902787077261869891116740584548001) := by simp only [q11EdgeEndpoint0082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P04LogP3 = N3.frac (1579720572882620648273564298815673995183746847763954080224921) (37784485121423973435928724566791050580116930023237782444359620249) := by simp only [q11EdgeEndpoint0082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge10 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge9.trans hBridge8
  have hInt11 : (37784485121423973435928724566791050580116930023237782444359620249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (126789905489289015884697424797155268432835224861167742902787077261869891116740584548001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1579720572882620648273564298815673995183746847763954080224921 : Int) * (116464461960389492041 : Int) * (126789905489289015884697424797155268432835224861167742902787077261869891116740584548001 : Int) = (183981306568532668626108810122756950748929158708849682765304998809442242219353761 : Int) * 37784485121423973435928724566791050580116930023237782444359620249 * 3355607601422589394249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04LogP3 * (q11EdgeEndpoint0082P04LogY ^ 2)) = N3.frac (183981306568532668626108810122756950748929158708849682765304998809442242219353761) (126789905489289015884697424797155268432835224861167742902787077261869891116740584548001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126789905489289015884697424797155268432835224861167742902787077261869891116740584548001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (126789905489289015884697424797155268432835224861167742902787077261869891116740584548001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (183981306568532668626108810122756950748929158708849682765304998809442242219353761 : Int) * 126789905489289015884697424797155268432835224861167742902787077261869891116740584548001 = (183981306568532668626108810122756950748929158708849682765304998809442242219353761 : Int) * 126789905489289015884697424797155268432835224861167742902787077261869891116740584548001 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P04LogP3 * (q11EdgeEndpoint0082P04LogY ^ 2)) = q11EdgeEndpoint0082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P04LogY ^ 2) 3 q11EdgeEndpoint0082P04LogP3 q11EdgeEndpoint0082P04LogP4 q11EdgeEndpoint0082P04LogP3_exact hBridge19
theorem q11EdgeEndpoint0082P04LogP5_exact : (q11EdgeEndpoint0082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P04LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogP5 = N3.frac (21427283880273630372823959474841049607167047580475763490367854429342592475746824302761064026072916201) (425457170643509915146107023414863725504097315110109477036316702140572233978295842686530294723014912053846249) := by simp only [q11EdgeEndpoint0082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P04LogP4 = N3.frac (183981306568532668626108810122756950748929158708849682765304998809442242219353761) (126789905489289015884697424797155268432835224861167742902787077261869891116740584548001) := by simp only [q11EdgeEndpoint0082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge10 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge9.trans hBridge8
  have hInt11 : (126789905489289015884697424797155268432835224861167742902787077261869891116740584548001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (425457170643509915146107023414863725504097315110109477036316702140572233978295842686530294723014912053846249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (183981306568532668626108810122756950748929158708849682765304998809442242219353761 : Int) * (116464461960389492041 : Int) * (425457170643509915146107023414863725504097315110109477036316702140572233978295842686530294723014912053846249 : Int) = (21427283880273630372823959474841049607167047580475763490367854429342592475746824302761064026072916201 : Int) * 126789905489289015884697424797155268432835224861167742902787077261869891116740584548001 * 3355607601422589394249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04LogP4 * (q11EdgeEndpoint0082P04LogY ^ 2)) = N3.frac (21427283880273630372823959474841049607167047580475763490367854429342592475746824302761064026072916201) (425457170643509915146107023414863725504097315110109477036316702140572233978295842686530294723014912053846249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (425457170643509915146107023414863725504097315110109477036316702140572233978295842686530294723014912053846249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (425457170643509915146107023414863725504097315110109477036316702140572233978295842686530294723014912053846249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21427283880273630372823959474841049607167047580475763490367854429342592475746824302761064026072916201 : Int) * 425457170643509915146107023414863725504097315110109477036316702140572233978295842686530294723014912053846249 = (21427283880273630372823959474841049607167047580475763490367854429342592475746824302761064026072916201 : Int) * 425457170643509915146107023414863725504097315110109477036316702140572233978295842686530294723014912053846249 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P04LogP4 * (q11EdgeEndpoint0082P04LogY ^ 2)) = q11EdgeEndpoint0082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P04LogY ^ 2) 4 q11EdgeEndpoint0082P04LogP4 q11EdgeEndpoint0082P04LogP5 q11EdgeEndpoint0082P04LogP4_exact hBridge19
theorem q11EdgeEndpoint0082P04LogP6_exact : (q11EdgeEndpoint0082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P04LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082P04LogP6 = N3.frac (2495517088388595175478470821966597793929936684863907337315967425465884528661873778231329337830644405840479031305949456241) (1427667315891109620604276033895220451036138228410835409645127717383008409758825780748738052863534862562819307353567543835490822001) := by simp only [q11EdgeEndpoint0082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P04LogP5 = N3.frac (21427283880273630372823959474841049607167047580475763490367854429342592475746824302761064026072916201) (425457170643509915146107023414863725504097315110109477036316702140572233978295842686530294723014912053846249) := by simp only [q11EdgeEndpoint0082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge10 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge9.trans hBridge8
  have hInt11 : (425457170643509915146107023414863725504097315110109477036316702140572233978295842686530294723014912053846249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1427667315891109620604276033895220451036138228410835409645127717383008409758825780748738052863534862562819307353567543835490822001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21427283880273630372823959474841049607167047580475763490367854429342592475746824302761064026072916201 : Int) * (116464461960389492041 : Int) * (1427667315891109620604276033895220451036138228410835409645127717383008409758825780748738052863534862562819307353567543835490822001 : Int) = (2495517088388595175478470821966597793929936684863907337315967425465884528661873778231329337830644405840479031305949456241 : Int) * 425457170643509915146107023414863725504097315110109477036316702140572233978295842686530294723014912053846249 * 3355607601422589394249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04LogP5 * (q11EdgeEndpoint0082P04LogY ^ 2)) = N3.frac (2495517088388595175478470821966597793929936684863907337315967425465884528661873778231329337830644405840479031305949456241) (1427667315891109620604276033895220451036138228410835409645127717383008409758825780748738052863534862562819307353567543835490822001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1427667315891109620604276033895220451036138228410835409645127717383008409758825780748738052863534862562819307353567543835490822001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1427667315891109620604276033895220451036138228410835409645127717383008409758825780748738052863534862562819307353567543835490822001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2495517088388595175478470821966597793929936684863907337315967425465884528661873778231329337830644405840479031305949456241 : Int) * 1427667315891109620604276033895220451036138228410835409645127717383008409758825780748738052863534862562819307353567543835490822001 = (2495517088388595175478470821966597793929936684863907337315967425465884528661873778231329337830644405840479031305949456241 : Int) * 1427667315891109620604276033895220451036138228410835409645127717383008409758825780748738052863534862562819307353567543835490822001 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P04LogP5 * (q11EdgeEndpoint0082P04LogY ^ 2)) = q11EdgeEndpoint0082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P04LogY ^ 2) 5 q11EdgeEndpoint0082P04LogP5 q11EdgeEndpoint0082P04LogP6 q11EdgeEndpoint0082P04LogP5_exact hBridge19
def q11EdgeEndpoint0082P04LogPositive : QI := ⟨((277432387123 : Rat) / 274877906944), ((554864774989 : Rat) / 549755813888)⟩
theorem q11EdgeEndpoint0082P04LogPositive_exact : logPos q11EdgeEndpoint0082P04LogArgument q11EdgeEndpoint0082P04LogK = q11EdgeEndpoint0082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082P04LogArgument q11EdgeEndpoint0082P04LogK q11EdgeEndpoint0082P04LogDown q11EdgeEndpoint0082P04LogUp q11EdgeEndpoint0082P04LogY q11EdgeEndpoint0082P04LogH0 q11EdgeEndpoint0082P04LogP6 q11EdgeEndpoint0082P04LogPositive
    q11EdgeEndpoint0082P04LogDown_exact q11EdgeEndpoint0082P04LogUp_exact q11EdgeEndpoint0082P04LogY_exact q11EdgeEndpoint0082P04LogH0_exact q11EdgeEndpoint0082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P04LogDown = N3.frac (23567868189) (34359738368) := by simp only [q11EdgeEndpoint0082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P04LogUp = N3.frac (754171782049) (1099511627776) := by simp only [q11EdgeEndpoint0082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P04LogY = N3.frac (-10791870179) (57927606557) := by simp only [q11EdgeEndpoint0082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P04LogH0 = N3.frac (1491628641925281387258078975509011300887071517258935004293930563247636470603835753458855320175959099922264793932) (1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785) := by simp only [q11EdgeEndpoint0082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082P04LogP6 = N3.frac (2495517088388595175478470821966597793929936684863907337315967425465884528661873778231329337830644405840479031305949456241) (1427667315891109620604276033895220451036138228410835409645127717383008409758825780748738052863534862562819307353567543835490822001) := by simp only [q11EdgeEndpoint0082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 34359738368 < (23567868189 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (57927606557 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-10791870179 : Int) * 1 < (0 : Int) * 57927606557 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpoint0082P04LogY) = N3.frac (10791870179) (57927606557) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10791870179) (57927606557))
  have hInt18 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-10791870179 : Int) * (1491628641925281387258078975509011300887071517258935004293930563247636470603835753458855320175959099922264793932 : Int) * (85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245 : Int) = (-16097462658935713349334213072622570403817183353746984494138906196208841419342345190766616833282430043174770647776330953828 : Int) * 57927606557 * 1474209096279761855981260836132502808871697196856529337930837372917082790734795094908827471215246670266577252785 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogH0) = N3.frac (-16097462658935713349334213072622570403817183353746984494138906196208841419342345190766616833282430043174770647776330953828) (85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-16097462658935713349334213072622570403817183353746984494138906196208841419342345190766616833282430043174770647776330953828 : Int) * (85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245 : Int) = (-32194925317871426698668426145245140807634366707493968988277812392417682838684690381533233666564860086349541295552661907656 : Int) * 1 * 85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogH0)) = N3.frac (-32194925317871426698668426145245140807634366707493968988277812392417682838684690381533233666564860086349541295552661907656) (85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1427667315891109620604276033895220451036138228410835409645127717383008409758825780748738052863534862562819307353567543835490822001 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (82701350569228431956522042683306726450401498284049872965606881404578400837531499085521242800533114730792065533060717569627163069858447460557 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10791870179 : Int) * (2495517088388595175478470821966597793929936684863907337315967425465884528661873778231329337830644405840479031305949456241 : Int) * (82701350569228431956522042683306726450401498284049872965606881404578400837531499085521242800533114730792065533060717569627163069858447460557 : Int) = (26931296447365787437949381320102944866399670924740922266999482759420684426723546401556742444462347915743039089025483362088513337139 : Int) * 57927606557 * 1427667315891109620604276033895220451036138228410835409645127717383008409758825780748738052863534862562819307353567543835490822001 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpoint0082P04LogY) * q11EdgeEndpoint0082P04LogP6) = N3.frac (26931296447365787437949381320102944866399670924740922266999482759420684426723546401556742444462347915743039089025483362088513337139) (82701350569228431956522042683306726450401498284049872965606881404578400837531499085521242800533114730792065533060717569627163069858447460557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (57927606557 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-10791870179 : Int) * (-10791870179 : Int) * (3355607601422589394249 : Int) = (116464461960389492041 : Int) * 57927606557 * 57927606557 := by decide +kernel
  have hBridge37 : (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) = N3.frac (116464461960389492041) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpoint0082P04LogY ^ 2) = (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogY) := pow_two q11EdgeEndpoint0082P04LogY
  have hBridge39 : (q11EdgeEndpoint0082P04LogY ^ 2) = N3.frac (116464461960389492041) (3355607601422589394249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3355607601422589394249 - (116464461960389492041 : Int) * 1) * (3355607601422589394249 : Int) = (3239143139462199902208 : Int) * 1 * 3355607601422589394249 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpoint0082P04LogY ^ 2)) = N3.frac (3239143139462199902208) (3355607601422589394249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (82701350569228431956522042683306726450401498284049872965606881404578400837531499085521242800533114730792065533060717569627163069858447460557 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3355607601422589394249 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (79831000563655846204163108769847791548540460602895285816628675527576473775691714724404093517605994991473651673192749911588670763777229062144 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3239143139462199902208 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (26931296447365787437949381320102944866399670924740922266999482759420684426723546401556742444462347915743039089025483362088513337139 : Int) * 3355607601422589394249 * (79831000563655846204163108769847791548540460602895285816628675527576473775691714724404093517605994991473651673192749911588670763777229062144 : Int) = (26931296447365787437949381320102944866399670924740922266999482759420684426723546401556742444462347915743039089025483362088513337139 : Int) * 82701350569228431956522042683306726450401498284049872965606881404578400837531499085521242800533114730792065533060717569627163069858447460557 * (3239143139462199902208 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpoint0082P04LogY) * q11EdgeEndpoint0082P04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P04LogY ^ 2))) = N3.frac (26931296447365787437949381320102944866399670924740922266999482759420684426723546401556742444462347915743039089025483362088513337139) (79831000563655846204163108769847791548540460602895285816628675527576473775691714724404093517605994991473651673192749911588670763777229062144) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (79831000563655846204163108769847791548540460602895285816628675527576473775691714724404093517605994991473651673192749911588670763777229062144 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (39915500281827923102081554384923895774270230301447642908314337763788236887845857362202046758802997495736825836596374955794335381888614531072 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (26931296447365787437949381320102944866399670924740922266999482759420684426723546401556742444462347915743039089025483362088513337139 : Int) * (39915500281827923102081554384923895774270230301447642908314337763788236887845857362202046758802997495736825836596374955794335381888614531072 : Int) = (26931296447365787437949381320102944866399670924740922266999482759420684426723546401556742444462347915743039089025483362088513337139 : Int) * 1 * 79831000563655846204163108769847791548540460602895285816628675527576473775691714724404093517605994991473651673192749911588670763777229062144 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpoint0082P04LogY) * q11EdgeEndpoint0082P04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P04LogY ^ 2)))) = N3.frac (26931296447365787437949381320102944866399670924740922266999482759420684426723546401556742444462347915743039089025483362088513337139) (39915500281827923102081554384923895774270230301447642908314337763788236887845857362202046758802997495736825836596374955794335381888614531072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeEndpoint0082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeEndpoint0082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeEndpoint0082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpoint0082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((754171782049 : Int) * 34359738368 - (23567868189 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge71 : (q11EdgeEndpoint0082P04LogUp - q11EdgeEndpoint0082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (754171782048 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (23567868189 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 34359738368 * (754171782048 : Int) = (1 : Int) * 1099511627776 * (23567868189 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P04LogUp - q11EdgeEndpoint0082P04LogDown) / q11EdgeEndpoint0082P04LogDown) = N3.frac (1) (754171782048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (39915500281827923102081554384923895774270230301447642908314337763788236887845857362202046758802997495736825836596374955794335381888614531072 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (15367467608503750394301398438195699873094038666057342519701020039058471201820655084447788002139154035858677947089604357980819122027116594462720 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-32194925317871426698668426145245140807634366707493968988277812392417682838684690381533233666564860086349541295552661907656 : Int) * 39915500281827923102081554384923895774270230301447642908314337763788236887845857362202046758802997495736825836596374955794335381888614531072 - (26931296447365787437949381320102944866399670924740922266999482759420684426723546401556742444462347915743039089025483362088513337139 : Int) * 85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245) * (15367467608503750394301398438195699873094038666057342519701020039058471201820655084447788002139154035858677947089604357980819122027116594462720 : Int) = (-5793553980861944532716233148007234150922264452823034637374286786348173227672251402200381468223168010950357050588099852268182312805004852937651 : Int) * 85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245 * 39915500281827923102081554384923895774270230301447642908314337763788236887845857362202046758802997495736825836596374955794335381888614531072 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P04LogY) * q11EdgeEndpoint0082P04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P04LogY ^ 2))))) = N3.frac (-5793553980861944532716233148007234150922264452823034637374286786348173227672251402200381468223168010950357050588099852268182312805004852937651) (15367467608503750394301398438195699873094038666057342519701020039058471201820655084447788002139154035858677947089604357980819122027116594462720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpoint0082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15367467608503750394301398438195699873094038666057342519701020039058471201820655084447788002139154035858677947089604357980819122027116594462720 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1465555916643500365667476505107469546613124720197424175233938220887992019826951511807230758870997813783519549092255054281312858774863872000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5793553980861944532716233148007234150922264452823034637374286786348173227672251402200381468223168010950357050588099852268182312805004852937651 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15367467608503750394301398438195699873094038666057342519701020039058471201820655084447788002139154035858677947089604357980819122027116594462720) * (1465555916643500365667476505107469546613124720197424175233938220887992019826951511807230758870997813783519549092255054281312858774863872000000000000000000000 : Int) = (1479175539922654675269154235540422226282434514315719696262617813621811034949910224703961552011824703122122161247026496559842487139578003148803055740425693373 : Int) * 15367467608503750394301398438195699873094038666057342519701020039058471201820655084447788002139154035858677947089604357980819122027116594462720 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P04LogY) * q11EdgeEndpoint0082P04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P04LogY ^ 2))))) + ((q11EdgeEndpoint0082P04LogK : Rat) * L2.lo)) = N3.frac (1479175539922654675269154235540422226282434514315719696262617813621811034949910224703961552011824703122122161247026496559842487139578003148803055740425693373) (1465555916643500365667476505107469546613124720197424175233938220887992019826951511807230758870997813783519549092255054281312858774863872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (39915500281827923102081554384923895774270230301447642908314337763788236887845857362202046758802997495736825836596374955794335381888614531072 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (15367467608503750394301398438195699873094038666057342519701020039058471201820655084447788002139154035858677947089604357980819122027116594462720 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-32194925317871426698668426145245140807634366707493968988277812392417682838684690381533233666564860086349541295552661907656 : Int) * 39915500281827923102081554384923895774270230301447642908314337763788236887845857362202046758802997495736825836596374955794335381888614531072 + (26931296447365787437949381320102944866399670924740922266999482759420684426723546401556742444462347915743039089025483362088513337139 : Int) * 85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245) * (15367467608503750394301398438195699873094038666057342519701020039058471201820655084447788002139154035858677947089604357980819122027116594462720 : Int) = (-5793553960124846268244576820786210534442996905695288025323776640758571502918324393623250739024476328714349155465959753718560123996849583340621 : Int) * 85397404512044577194938574880276472232017044312344808664185243815892259285880775187892031538750051774906597406375412511245 * 39915500281827923102081554384923895774270230301447642908314337763788236887845857362202046758802997495736825836596374955794335381888614531072 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P04LogY) * q11EdgeEndpoint0082P04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P04LogY ^ 2))))) = N3.frac (-5793553960124846268244576820786210534442996905695288025323776640758571502918324393623250739024476328714349155465959753718560123996849583340621) (15367467608503750394301398438195699873094038666057342519701020039058471201820655084447788002139154035858677947089604357980819122027116594462720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15367467608503750394301398438195699873094038666057342519701020039058471201820655084447788002139154035858677947089604357980819122027116594462720 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (754171782048 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (5122489202834583464767132812731899957698012888685780839900340013019490400606885028149262667379718011952892649029868119326939707342372198154240 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5793553960124846268244576820786210534442996905695288025323776640758571502918324393623250739024476328714349155465959753718560123996849583340621 : Int) * 754171782048 + (1 : Int) * 15367467608503750394301398438195699873094038666057342519701020039058471201820655084447788002139154035858677947089604357980819122027116594462720) * (5122489202834583464767132812731899957698012888685780839900340013019490400606885028149262667379718011952892649029868119326939707342372198154240 : Int) = (-1931184653368156551275182749574173722669153884052600354192442143914189518219533251602335241823212025670747273505476758844797433579796036905327 : Int) * 15367467608503750394301398438195699873094038666057342519701020039058471201820655084447788002139154035858677947089604357980819122027116594462720 * 754171782048 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P04LogY) * q11EdgeEndpoint0082P04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P04LogY ^ 2))))) + ((q11EdgeEndpoint0082P04LogUp - q11EdgeEndpoint0082P04LogDown) / q11EdgeEndpoint0082P04LogDown)) = N3.frac (-1931184653368156551275182749574173722669153884052600354192442143914189518219533251602335241823212025670747273505476758844797433579796036905327) (5122489202834583464767132812731899957698012888685780839900340013019490400606885028149262667379718011952892649029868119326939707342372198154240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpoint0082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5122489202834583464767132812731899957698012888685780839900340013019490400606885028149262667379718011952892649029868119326939707342372198154240 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (488518638881166788555825501702489848871041573399141391744646073629330673275650503935743586290332604594506516364085018093770952924954624000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1931184653368156551275182749574173722669153884052600354192442143914189518219533251602335241823212025670747273505476758844797433579796036905327 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5122489202834583464767132812731899957698012888685780839900340013019490400606885028149262667379718011952892649029868119326939707342372198154240) * (488518638881166788555825501702489848871041573399141391744646073629330673275650503935743586290332604594506516364085018093770952924954624000000000000000000000 : Int) = (493058513967413913938894480112777018456990118992259532191780592514698048778833526778644071222327049354452593472594211590221447178792870624390435791167588289 : Int) * 5122489202834583464767132812731899957698012888685780839900340013019490400606885028149262667379718011952892649029868119326939707342372198154240 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P04LogY) * q11EdgeEndpoint0082P04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P04LogY ^ 2))))) + ((q11EdgeEndpoint0082P04LogUp - q11EdgeEndpoint0082P04LogDown) / q11EdgeEndpoint0082P04LogDown)) + ((q11EdgeEndpoint0082P04LogK : Rat) * L2.hi)) = N3.frac (493058513967413913938894480112777018456990118992259532191780592514698048778833526778644071222327049354452593472594211590221447178792870624390435791167588289) (488518638881166788555825501702489848871041573399141391744646073629330673275650503935743586290332604594506516364085018093770952924954624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1465555916643500365667476505107469546613124720197424175233938220887992019826951511807230758870997813783519549092255054281312858774863872000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1109729548492 : Int) * 1465555916643500365667476505107469546613124720197424175233938220887992019826951511807230758870997813783519549092255054281312858774863872000000000000000000000 ≤ (1479175539922654675269154235540422226282434514315719696262617813621811034949910224703961552011824703122122161247026496559842487139578003148803055740425693373 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1479175539922654675269154235540422226282434514315719696262617813621811034949910224703961552011824703122122161247026496559842487139578003148803055740425693373 : Int) * 1099511627776 < ((1109729548492 : Int)+1) * 1465555916643500365667476505107469546613124720197424175233938220887992019826951511807230758870997813783519549092255054281312858774863872000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P04LogY) * q11EdgeEndpoint0082P04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P04LogY ^ 2))))) + ((q11EdgeEndpoint0082P04LogK : Rat) * L2.lo))) = N3.frac (1109729548492) 1099511627776 := root129_rdn_cert (1109729548492 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (488518638881166788555825501702489848871041573399141391744646073629330673275650503935743586290332604594506516364085018093770952924954624000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1109729549978 : Int)-1) * 488518638881166788555825501702489848871041573399141391744646073629330673275650503935743586290332604594506516364085018093770952924954624000000000000000000000 < (493058513967413913938894480112777018456990118992259532191780592514698048778833526778644071222327049354452593472594211590221447178792870624390435791167588289 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (493058513967413913938894480112777018456990118992259532191780592514698048778833526778644071222327049354452593472594211590221447178792870624390435791167588289 : Int) * 1099511627776 ≤ (1109729549978 : Int) * 488518638881166788555825501702489848871041573399141391744646073629330673275650503935743586290332604594506516364085018093770952924954624000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P04LogY) * q11EdgeEndpoint0082P04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P04LogY ^ 2))))) + ((q11EdgeEndpoint0082P04LogUp - q11EdgeEndpoint0082P04LogDown) / q11EdgeEndpoint0082P04LogDown)) + ((q11EdgeEndpoint0082P04LogK : Rat) * L2.hi))) = N3.frac (1109729549978) 1099511627776 := root129_rup_cert (1109729549978 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpoint0082P04LogPositive.lo = N3.frac (277432387123) (274877906944) := by simp only [q11EdgeEndpoint0082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpoint0082P04LogPositive.hi = N3.frac (554864774989) (549755813888) := by simp only [q11EdgeEndpoint0082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1109729548492 : Int) * 274877906944 = (277432387123 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P04LogY) * q11EdgeEndpoint0082P04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P04LogY ^ 2))))) + ((q11EdgeEndpoint0082P04LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1109729549978 : Int) * 549755813888 = (554864774989 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P04LogY * q11EdgeEndpoint0082P04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P04LogY) * q11EdgeEndpoint0082P04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P04LogY ^ 2))))) + ((q11EdgeEndpoint0082P04LogUp - q11EdgeEndpoint0082P04LogDown) / q11EdgeEndpoint0082P04LogDown)) + ((q11EdgeEndpoint0082P04LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpoint0082P04LogValue : QI := ⟨((277432387123 : Rat) / 274877906944), ((554864774989 : Rat) / 549755813888)⟩
theorem q11EdgeEndpoint0082P04LogValue_exact : logI q11EdgeEndpoint0082P04LogArgument = q11EdgeEndpoint0082P04LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082P04LogArgument q11EdgeEndpoint0082P04LogK q11EdgeEndpoint0082P04LogPositive q11EdgeEndpoint0082P04LogValue q11EdgeEndpoint0082P04LogK_exact q11EdgeEndpoint0082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P04LogArgument = N3.frac (17147881) (6250000) := by simp only [q11EdgeEndpoint0082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6250000 < (17147881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P04LogPositive.lo = N3.frac (277432387123) (274877906944) := by simp only [q11EdgeEndpoint0082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P04LogPositive.hi = N3.frac (554864774989) (549755813888) := by simp only [q11EdgeEndpoint0082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P04LogValue.lo = N3.frac (277432387123) (274877906944) := by simp only [q11EdgeEndpoint0082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P04LogValue.hi = N3.frac (554864774989) (549755813888) := by simp only [q11EdgeEndpoint0082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (277432387123 : Int) * 274877906944 = (277432387123 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P04LogPositive.lo = q11EdgeEndpoint0082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (554864774989 : Int) * 549755813888 = (554864774989 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P04LogPositive.hi = q11EdgeEndpoint0082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082P04AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082P04AtanArgument = q11EdgeEndpoint0082P04AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P04AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P04AtanArgument = q11EdgeEndpoint0082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P04AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082P04AtanMagnitude = q11EdgeEndpoint0082P04AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P04AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P04AtanMagnitude = q11EdgeEndpoint0082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P04AtanIndex_exact : atIdx q11EdgeEndpoint0082P04AtanReduced = q11EdgeEndpoint0082P04AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082P04AtanIndex]
theorem q11EdgeEndpoint0082P04AtanRatio_exact : (q11EdgeEndpoint0082P04AtanReduced - (q11EdgeEndpoint0082P04AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082P04AtanReduced * ((q11EdgeEndpoint0082P04AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082P04AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P04AtanReduced - ((q11EdgeEndpoint0082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P04AtanReduced * ((q11EdgeEndpoint0082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082P04AtanReduced * ((q11EdgeEndpoint0082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P04AtanReduced - ((q11EdgeEndpoint0082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P04AtanReduced * ((q11EdgeEndpoint0082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082P04AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P04AtanReduced - ((q11EdgeEndpoint0082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P04AtanReduced * ((q11EdgeEndpoint0082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082P04AtanDown_exact : rdn q11EdgeEndpoint0082P04AtanRatio = q11EdgeEndpoint0082P04AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082P04AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082P04AtanRatio) = q11EdgeEndpoint0082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082P04AtanUp_exact : rup q11EdgeEndpoint0082P04AtanRatio = q11EdgeEndpoint0082P04AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082P04AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P04AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082P04AtanRatio) = q11EdgeEndpoint0082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082P04AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082P04AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082P04AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082P04AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P04AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P04AtanH6_exact : hsum (-q11EdgeEndpoint0082P04AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082P04AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082P04AtanH5_exact : hsum (-q11EdgeEndpoint0082P04AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082P04AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH6)) = q11EdgeEndpoint0082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P04AtanDown ^ 2) 5 0 q11EdgeEndpoint0082P04AtanH6 q11EdgeEndpoint0082P04AtanH5 q11EdgeEndpoint0082P04AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082P04AtanH4_exact : hsum (-q11EdgeEndpoint0082P04AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082P04AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P04AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH5)) = q11EdgeEndpoint0082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P04AtanDown ^ 2) 4 1 q11EdgeEndpoint0082P04AtanH5 q11EdgeEndpoint0082P04AtanH4 q11EdgeEndpoint0082P04AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082P04AtanH3_exact : hsum (-q11EdgeEndpoint0082P04AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082P04AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P04AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P04AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH4)) = q11EdgeEndpoint0082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P04AtanDown ^ 2) 3 2 q11EdgeEndpoint0082P04AtanH4 q11EdgeEndpoint0082P04AtanH3 q11EdgeEndpoint0082P04AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082P04AtanH2_exact : hsum (-q11EdgeEndpoint0082P04AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082P04AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P04AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P04AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH3)) = q11EdgeEndpoint0082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P04AtanDown ^ 2) 2 3 q11EdgeEndpoint0082P04AtanH3 q11EdgeEndpoint0082P04AtanH2 q11EdgeEndpoint0082P04AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082P04AtanH1_exact : hsum (-q11EdgeEndpoint0082P04AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082P04AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P04AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P04AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH2)) = q11EdgeEndpoint0082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P04AtanDown ^ 2) 1 4 q11EdgeEndpoint0082P04AtanH2 q11EdgeEndpoint0082P04AtanH1 q11EdgeEndpoint0082P04AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082P04AtanH0_exact : hsum (-q11EdgeEndpoint0082P04AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082P04AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P04AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P04AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P04AtanDown ^ 2)) * q11EdgeEndpoint0082P04AtanH1)) = q11EdgeEndpoint0082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P04AtanDown ^ 2) 0 5 q11EdgeEndpoint0082P04AtanH1 q11EdgeEndpoint0082P04AtanH0 q11EdgeEndpoint0082P04AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082P04AtanP0_exact : (q11EdgeEndpoint0082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P04AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P04AtanP1_exact : (q11EdgeEndpoint0082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P04AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04AtanP0 * (q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P04AtanP0 * (q11EdgeEndpoint0082P04AtanDown ^ 2)) = q11EdgeEndpoint0082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P04AtanDown ^ 2) 0 q11EdgeEndpoint0082P04AtanP0 q11EdgeEndpoint0082P04AtanP1 q11EdgeEndpoint0082P04AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082P04AtanP2_exact : (q11EdgeEndpoint0082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P04AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P04AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04AtanP1 * (q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P04AtanP1 * (q11EdgeEndpoint0082P04AtanDown ^ 2)) = q11EdgeEndpoint0082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P04AtanDown ^ 2) 1 q11EdgeEndpoint0082P04AtanP1 q11EdgeEndpoint0082P04AtanP2 q11EdgeEndpoint0082P04AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082P04AtanP3_exact : (q11EdgeEndpoint0082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P04AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P04AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04AtanP2 * (q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P04AtanP2 * (q11EdgeEndpoint0082P04AtanDown ^ 2)) = q11EdgeEndpoint0082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P04AtanDown ^ 2) 2 q11EdgeEndpoint0082P04AtanP2 q11EdgeEndpoint0082P04AtanP3 q11EdgeEndpoint0082P04AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082P04AtanP4_exact : (q11EdgeEndpoint0082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P04AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P04AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04AtanP3 * (q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P04AtanP3 * (q11EdgeEndpoint0082P04AtanDown ^ 2)) = q11EdgeEndpoint0082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P04AtanDown ^ 2) 3 q11EdgeEndpoint0082P04AtanP3 q11EdgeEndpoint0082P04AtanP4 q11EdgeEndpoint0082P04AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082P04AtanP5_exact : (q11EdgeEndpoint0082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P04AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P04AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04AtanP4 * (q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P04AtanP4 * (q11EdgeEndpoint0082P04AtanDown ^ 2)) = q11EdgeEndpoint0082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P04AtanDown ^ 2) 4 q11EdgeEndpoint0082P04AtanP4 q11EdgeEndpoint0082P04AtanP5 q11EdgeEndpoint0082P04AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082P04AtanP6_exact : (q11EdgeEndpoint0082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P04AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082P04AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P04AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanDown) := pow_two q11EdgeEndpoint0082P04AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P04AtanP5 * (q11EdgeEndpoint0082P04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P04AtanP5 * (q11EdgeEndpoint0082P04AtanDown ^ 2)) = q11EdgeEndpoint0082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P04AtanDown ^ 2) 5 q11EdgeEndpoint0082P04AtanP5 q11EdgeEndpoint0082P04AtanP6 q11EdgeEndpoint0082P04AtanP5_exact hBridge19
def q11EdgeEndpoint0082P04AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P04AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P04AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P04AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082P04AtanSeries_exact : atser q11EdgeEndpoint0082P04AtanRatio = q11EdgeEndpoint0082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082P04AtanRatio q11EdgeEndpoint0082P04AtanDown q11EdgeEndpoint0082P04AtanUp q11EdgeEndpoint0082P04AtanH0 q11EdgeEndpoint0082P04AtanP6 q11EdgeEndpoint0082P04AtanSeries
    q11EdgeEndpoint0082P04AtanDown_exact q11EdgeEndpoint0082P04AtanUp_exact q11EdgeEndpoint0082P04AtanH0_exact q11EdgeEndpoint0082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P04AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P04AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P04AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanH0) - ((q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanH0) + ((q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082P04AtanUp - q11EdgeEndpoint0082P04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanH0) + ((q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P04AtanUp - q11EdgeEndpoint0082P04AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082P04AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082P04AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanH0) - ((q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanH0) + ((q11EdgeEndpoint0082P04AtanDown * q11EdgeEndpoint0082P04AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P04AtanUp - q11EdgeEndpoint0082P04AtanDown)) = q11EdgeEndpoint0082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082P04AtanShifted_exact : atanS q11EdgeEndpoint0082P04AtanReduced = q11EdgeEndpoint0082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082P04AtanReduced q11EdgeEndpoint0082P04AtanRatio q11EdgeEndpoint0082P04AtanIndex q11EdgeEndpoint0082P04AtanSeries q11EdgeEndpoint0082P04AtanShifted
    q11EdgeEndpoint0082P04AtanIndex_exact q11EdgeEndpoint0082P04AtanRatio_exact q11EdgeEndpoint0082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P04AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P04AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082P04AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082P04AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082P04AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082P04AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082P04AtanSeries.lo) = q11EdgeEndpoint0082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082P04AtanSeries.hi) = q11EdgeEndpoint0082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082P04AtanPositive_exact : atanP q11EdgeEndpoint0082P04AtanMagnitude = q11EdgeEndpoint0082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082P04AtanMagnitude q11EdgeEndpoint0082P04AtanReduced q11EdgeEndpoint0082P04AtanShifted q11EdgeEndpoint0082P04AtanPositive
    q11EdgeEndpoint0082P04AtanReduced_exact q11EdgeEndpoint0082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P04AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P04AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P04AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P04AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P04AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P04AtanShifted.lo = q11EdgeEndpoint0082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P04AtanShifted.hi = q11EdgeEndpoint0082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082P04AtanValue_exact : atanI q11EdgeEndpoint0082P04AtanArgument = q11EdgeEndpoint0082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082P04AtanArgument q11EdgeEndpoint0082P04AtanMagnitude q11EdgeEndpoint0082P04AtanPositive q11EdgeEndpoint0082P04AtanValue
    q11EdgeEndpoint0082P04AtanMagnitude_exact q11EdgeEndpoint0082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P04AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P04AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P04AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082P04AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082P04AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082P04AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082P04AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082P04AtanPositive.lo) = q11EdgeEndpoint0082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082P04AtanPositive.hi) = q11EdgeEndpoint0082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082P04 : EV := ⟨⟨((-225538262047 : Rat) / 274877906944), ((-225538261739 : Rat) / 274877906944)⟩, ⟨((277432387123 : Rat) / 549755813888), ((554864774989 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082P04AtU_exact : edge q11EdgeEndpoint0082P04U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P04 := by
  refine q11Edge082_exact q11EdgeEndpoint0082P04U q11EdgeEndpoint0082Y q11EdgeEndpoint0082P04LogArgument q11EdgeEndpoint0082P04AtanArgument q11EdgeEndpoint0082P04LogValue q11EdgeEndpoint0082P04AtanValue q11EdgeEndpoint0082P04
    q11EdgeEndpoint0082P04LogArgument_exact q11EdgeEndpoint0082P04AtanArgument_exact q11EdgeEndpoint0082P04LogValue_exact q11EdgeEndpoint0082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P04U = N3.frac (4141) (2500) := by simp only [q11EdgeEndpoint0082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 2500 ≤ (4141 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082P04LogValue.lo = N3.frac (277432387123) (274877906944) := by simp only [q11EdgeEndpoint0082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082P04LogValue.hi = N3.frac (554864774989) (549755813888) := by simp only [q11EdgeEndpoint0082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (277432387123 : Int) * (549755813888 : Int) = (277432387123 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.lo) = N3.frac (277432387123) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (554864774989 : Int) * (1099511627776 : Int) = (554864774989 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.hi) = N3.frac (554864774989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082P04AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082P04AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((277432387123 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272323426765 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.lo) - (1 : Rat)) = N3.frac (-272323426765) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (274877906944000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4141 : Int) * (-272323426765 : Int) * (274877906944000 : Int) = (-225538262046773 : Int) * 2500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.lo) - (1 : Rat))) = N3.frac (-225538262046773) (274877906944000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P04AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (274877906944000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (274877906944000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-225538262046773 : Int) * 1 + (0 : Int) * 274877906944000) * (274877906944000 : Int) = (-225538262046773 : Int) * 274877906944000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P04AtanValue.lo)) = N3.frac (-225538262046773) (274877906944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((554864774989 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544646852787 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.hi) - (1 : Rat)) = N3.frac (-544646852787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4141 : Int) * (-544646852787 : Int) * (2748779069440000 : Int) = (-2255382617390967 : Int) * 2500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2255382617390967) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P04AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-2255382617390967 : Int) * 1 + (0 : Int) * 2748779069440000) * (2748779069440000 : Int) = (-2255382617390967 : Int) * 2748779069440000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P04AtanValue.hi)) = N3.frac (-2255382617390967) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (274877906944000 : Nat) := by decide +kernel
  have hInt79 : (-902153048188 : Int) * 274877906944000 ≤ (-225538262046773 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-225538262046773 : Int) * 1099511627776 < ((-902153048188 : Int)+1) * 274877906944000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P04AtanValue.lo))) = N3.frac (-902153048188) 1099511627776 := root129_rdn_cert (-902153048188 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748779069440000 : Nat) := by decide +kernel
  have hInt83 : ((-902153046956 : Int)-1) * 2748779069440000 < (-2255382617390967 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2255382617390967 : Int) * 1099511627776 ≤ (-902153046956 : Int) * 2748779069440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P04AtanValue.hi))) = N3.frac (-902153046956) 1099511627776 := root129_rup_cert (-902153046956 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082P04.g.lo = N3.frac (-225538262047) (274877906944) := by simp only [q11EdgeEndpoint0082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-902153048188 : Int) * 274877906944 = (-225538262047 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P04AtanValue.lo))) = q11EdgeEndpoint0082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082P04.g.hi = N3.frac (-225538261739) (274877906944) := by simp only [q11EdgeEndpoint0082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-902153046956 : Int) * 274877906944 = (-225538261739 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P04AtanValue.hi))) = q11EdgeEndpoint0082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082P04.l.lo = N3.frac (277432387123) (549755813888) := by simp only [q11EdgeEndpoint0082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (277432387123 : Int) * 549755813888 = (277432387123 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.lo) = q11EdgeEndpoint0082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082P04.l.hi = N3.frac (554864774989) (1099511627776) := by simp only [q11EdgeEndpoint0082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (554864774989 : Int) * 1099511627776 = (554864774989 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P04LogValue.hi) = q11EdgeEndpoint0082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082P04.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082P04AtanValue.lo = q11EdgeEndpoint0082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082P04.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082P04AtanValue.hi = q11EdgeEndpoint0082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082P04_exact : edge (q11EdgeEndpoint0082X - pinnedEdge 4) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P04 := by
  rw [q11EdgeEndpoint0082P04U_exact]
  exact q11EdgeEndpoint0082P04AtU_exact

end Li2Lean.P0.Q11Data
end
