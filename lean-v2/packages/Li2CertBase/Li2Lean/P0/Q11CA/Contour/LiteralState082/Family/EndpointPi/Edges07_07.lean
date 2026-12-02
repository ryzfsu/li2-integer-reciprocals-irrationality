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

def q11EdgeEndpointPi082P07U : Rat := ((-797 : Rat) / 625)
def q11EdgeEndpointPi082P07LogArgument : Rat := ((635209 : Rat) / 390625)
def q11EdgeEndpointPi082P07AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P07U_exact : q11EdgeEndpointPi082X - pinnedEdge 7 = q11EdgeEndpointPi082P07U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 32 - (36 : Int) * 5000) * (625 : Int) = (-797 : Int) * 5000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X - pinnedEdge 7) = N3.frac (-797) (625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082P07U = N3.frac (-797) (625) := by simp only [q11EdgeEndpointPi082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-797 : Int) * 625 = (-797 : Int) * 625 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X - pinnedEdge 7) = q11EdgeEndpointPi082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082P07LogArgument_exact : q11EdgeEndpointPi082P07U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082P07LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082P07U = N3.frac (-797) (625) := by simp only [q11EdgeEndpointPi082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-797 : Int) * (-797 : Int) * (390625 : Int) = (635209 : Int) * 625 * 625 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07U * q11EdgeEndpointPi082P07U) = N3.frac (635209) (390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07U ^ 2) = (q11EdgeEndpointPi082P07U * q11EdgeEndpointPi082P07U) := pow_two q11EdgeEndpointPi082P07U
  have hBridge8 : (q11EdgeEndpointPi082P07U ^ 2) = N3.frac (635209) (390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpointPi082Y ^ 2) = (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082Y) := pow_two q11EdgeEndpointPi082Y
  have hBridge16 : (q11EdgeEndpointPi082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((635209 : Int) * 1 + (0 : Int) * 390625) * (390625 : Int) = (635209 : Int) * 390625 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082P07U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (635209) (390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082P07LogArgument = N3.frac (635209) (390625) := by simp only [q11EdgeEndpointPi082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (635209 : Int) * 390625 = (635209 : Int) * 390625 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082P07U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082P07AtanArgument_exact : q11EdgeEndpointPi082P07U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P07AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082P07U = N3.frac (-797) (625) := by simp only [q11EdgeEndpointPi082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082P07U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082P07U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082P07AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082P07U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082P07AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082P07LogK : Int := 1
def q11EdgeEndpointPi082P07LogDown : Rat := ((446988596203 : Rat) / 549755813888)
def q11EdgeEndpointPi082P07LogUp : Rat := ((893977192407 : Rat) / 1099511627776)
def q11EdgeEndpointPi082P07LogY : Rat := ((-102767217685 : Rat) / 996744410091)
theorem q11EdgeEndpointPi082P07LogK_exact : logRed q11EdgeEndpointPi082P07LogArgument = q11EdgeEndpointPi082P07LogK := by
  have hBridge1 : q11EdgeEndpointPi082P07LogArgument = N3.frac (635209) (390625) := by simp only [q11EdgeEndpointPi082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-159686 : Int) * 635209 + (259671 : Int) * 390625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082P07LogArgument.num = (635209 : Int) ∧ q11EdgeEndpointPi082P07LogArgument.den = (390625 : Nat) := N3.canonical hInt2 (-159686) (259671) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 19 ≤ 635209 := by decide +kernel
  have hInt6 : (635209 : Nat) < 2 ^ (19 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 635209 = 19 := N3.log2 hInt5 hInt6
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
  have hInt21 : (635209 : Int) * 1 * (781250 : Int) = (635209 : Int) * 390625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P07LogArgument / pow2z (1 : Int)) = N3.frac (635209) (781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (635209 : Int) * 3 ≤ (4 : Int) * 781250 := by decide +kernel
  have hBridge42 : (q11EdgeEndpointPi082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (781250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 781250 ≤ (635209 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (19 : Int) - 18 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 635209 : Int) - (Nat.log2 390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpointPi082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeEndpointPi082P07LogDown_exact : rdn (q11EdgeEndpointPi082P07LogArgument / pow2z q11EdgeEndpointPi082P07LogK) = q11EdgeEndpointPi082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpointPi082P07LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P07LogArgument = N3.frac (635209) (390625) := by simp only [q11EdgeEndpointPi082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (635209 : Int) * 1 * (781250 : Int) = (635209 : Int) * 390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07LogArgument / pow2z q11EdgeEndpointPi082P07LogK) = N3.frac (635209) (781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781250 : Nat) := by decide +kernel
  have hInt17 : (893977192406 : Int) * 781250 ≤ (635209 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (635209 : Int) * 1099511627776 < ((893977192406 : Int)+1) * 781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpointPi082P07LogArgument / pow2z q11EdgeEndpointPi082P07LogK)) = N3.frac (893977192406) 1099511627776 := root129_rdn_cert (893977192406 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082P07LogDown = N3.frac (446988596203) (549755813888) := by simp only [q11EdgeEndpointPi082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (893977192406 : Int) * 549755813888 = (446988596203 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpointPi082P07LogArgument / pow2z q11EdgeEndpointPi082P07LogK)) = q11EdgeEndpointPi082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082P07LogUp_exact : rup (q11EdgeEndpointPi082P07LogArgument / pow2z q11EdgeEndpointPi082P07LogK) = q11EdgeEndpointPi082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpointPi082P07LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P07LogArgument = N3.frac (635209) (390625) := by simp only [q11EdgeEndpointPi082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (635209 : Int) * 1 * (781250 : Int) = (635209 : Int) * 390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07LogArgument / pow2z q11EdgeEndpointPi082P07LogK) = N3.frac (635209) (781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781250 : Nat) := by decide +kernel
  have hInt17 : ((893977192407 : Int)-1) * 781250 < (635209 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (635209 : Int) * 1099511627776 ≤ (893977192407 : Int) * 781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpointPi082P07LogArgument / pow2z q11EdgeEndpointPi082P07LogK)) = N3.frac (893977192407) 1099511627776 := root129_rup_cert (893977192407 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082P07LogUp = N3.frac (893977192407) (1099511627776) := by simp only [q11EdgeEndpointPi082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (893977192407 : Int) * 1099511627776 = (893977192407 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpointPi082P07LogArgument / pow2z q11EdgeEndpointPi082P07LogK)) = q11EdgeEndpointPi082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082P07LogY_exact : logCoordinate q11EdgeEndpointPi082P07LogDown = q11EdgeEndpointPi082P07LogY := by
  have hBridge1 : q11EdgeEndpointPi082P07LogDown = N3.frac (446988596203) (549755813888) := by simp only [q11EdgeEndpointPi082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((446988596203 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-102767217685 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082P07LogDown - (1 : Rat)) = N3.frac (-102767217685) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((446988596203 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (996744410091 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082P07LogDown + (1 : Rat)) = N3.frac (996744410091) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-102767217685 : Int) * 549755813888 * (996744410091 : Int) = (-102767217685 : Int) * 549755813888 * (996744410091 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082P07LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P07LogDown + (1 : Rat))) = N3.frac (-102767217685) (996744410091) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082P07LogDown = ((q11EdgeEndpointPi082P07LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082P07LogDown = N3.frac (-102767217685) (996744410091) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-102767217685 : Int) * 996744410091 = (-102767217685 : Int) * 996744410091 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082P07LogDown = q11EdgeEndpointPi082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082P07LogH0 : Rat := ((6799580853362739936656267537841849221258932084878526840288085828160535830295157564811293634762573924267257457852277761332 : Rat) / 6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807)
def q11EdgeEndpointPi082P07LogH1 : Rat := ((2287860368057438219299428902186874974742576510249133831770571635652248701865028027911574754246189 : Rat) / 6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647)
def q11EdgeEndpointPi082P07LogH2 : Rat := ((6916929172189671412463763614963675983525042088564309452948936600030522912 : Rat) / 34321866428586744204088471067128683980270600677214434644002283869094921435)
def q11EdgeEndpointPi082P07LogH3 : Rat := ((995272866332169064882009830970799920132487654261 : Rat) / 6909287669536204038162148712451832424766747104727)
def q11EdgeEndpointPi082P07LogH4 : Rat := ((111348924432329868684284 : Rat) / 993499419047655582628281)
def q11EdgeEndpointPi082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P07LogP1 : Rat := ((10561101030716176759225 : Rat) / 993499419047655582628281)
def q11EdgeEndpointPi082P07LogP2 : Rat := ((111536854980994291119539328153954023622600625 : Rat) / 987041095648029148308878387493118917823821014961)
def q11EdgeEndpointPi082P07LogP3 : Rat := ((1177951994102619541701123942074449710565524386473826960078959515625 : Rat) / 980624755102478405831099173346533828007731447920412418400065253402712041)
def q11EdgeEndpointPi082P07LogP4 : Rat := ((12440470019051351009216908392258796863311697497866908473249200039348271269760288250390625 : Rat) / 974250124498061825697367220684015103889043898002688458565725204127449438891499299165372185831521)
def q11EdgeEndpointPi082P07LogP5 : Rat := ((131385060740796918267812201289538922137123547870834796694803717842978372925788975493380426571610353152822265625 : Rat) / 967916932695930547765044040224571160981376505782362787892432708952937046781475359920050346412884142327631489486635845401)
def q11EdgeEndpointPi082P07LogP6 : Rat := ((1387570900410337823550940969554425781757920653806592431910900753751554540616539621189539811142355608783038957009567105107734619140625 : Rat) / 961624910319795748232326220148977991432056012328344552355077207262944163201805930430778581396510722850351950246904695809226474299799733966385681)
theorem q11EdgeEndpointPi082P07LogH6_exact : hsum (q11EdgeEndpointPi082P07LogY ^ 2) 6 0 = q11EdgeEndpointPi082P07LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge8 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082P07LogH5_exact : hsum (q11EdgeEndpointPi082P07LogY ^ 2) 5 1 = q11EdgeEndpointPi082P07LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge8 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10561101030716176759225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 993499419047655582628281 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH6)) = q11EdgeEndpointPi082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P07LogY ^ 2) 5 0 q11EdgeEndpointPi082P07LogH6 q11EdgeEndpointPi082P07LogH5 q11EdgeEndpointPi082P07LogH6_exact hBridge32
theorem q11EdgeEndpointPi082P07LogH4_exact : hsum (q11EdgeEndpointPi082P07LogY ^ 2) 4 2 = q11EdgeEndpointPi082P07LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge8 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P07LogH4 = N3.frac (111348924432329868684284) (993499419047655582628281) := by simp only [q11EdgeEndpointPi082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10561101030716176759225 : Int) * (1 : Int) * (993499419047655582628281 : Int) = (960100093701470614475 : Int) * 993499419047655582628281 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH5) = N3.frac (960100093701470614475) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 993499419047655582628281 + (960100093701470614475 : Int) * 9) * (993499419047655582628281 : Int) = (111348924432329868684284 : Int) * 9 * 993499419047655582628281 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH5)) = N3.frac (111348924432329868684284) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (111348924432329868684284 : Int) * 993499419047655582628281 = (111348924432329868684284 : Int) * 993499419047655582628281 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH5)) = q11EdgeEndpointPi082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P07LogY ^ 2) 4 1 q11EdgeEndpointPi082P07LogH5 q11EdgeEndpointPi082P07LogH4 q11EdgeEndpointPi082P07LogH5_exact hBridge32
theorem q11EdgeEndpointPi082P07LogH3_exact : hsum (q11EdgeEndpointPi082P07LogY ^ 2) 3 3 = q11EdgeEndpointPi082P07LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge8 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P07LogH3 = N3.frac (995272866332169064882009830970799920132487654261) (6909287669536204038162148712451832424766747104727) := by simp only [q11EdgeEndpointPi082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P07LogH4 = N3.frac (111348924432329868684284) (993499419047655582628281) := by simp only [q11EdgeEndpointPi082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (987041095648029148308878387493118917823821014961 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10561101030716176759225 : Int) * (111348924432329868684284 : Int) * (987041095648029148308878387493118917823821014961 : Int) = (1175967240591416653304491925383000329809519900 : Int) * 993499419047655582628281 * 993499419047655582628281 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH4) = N3.frac (1175967240591416653304491925383000329809519900) (987041095648029148308878387493118917823821014961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (987041095648029148308878387493118917823821014961 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6909287669536204038162148712451832424766747104727 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 987041095648029148308878387493118917823821014961 + (1175967240591416653304491925383000329809519900 : Int) * 7) * (6909287669536204038162148712451832424766747104727 : Int) = (995272866332169064882009830970799920132487654261 : Int) * 7 * 987041095648029148308878387493118917823821014961 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH4)) = N3.frac (995272866332169064882009830970799920132487654261) (6909287669536204038162148712451832424766747104727) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6909287669536204038162148712451832424766747104727 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6909287669536204038162148712451832424766747104727 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (995272866332169064882009830970799920132487654261 : Int) * 6909287669536204038162148712451832424766747104727 = (995272866332169064882009830970799920132487654261 : Int) * 6909287669536204038162148712451832424766747104727 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH4)) = q11EdgeEndpointPi082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P07LogY ^ 2) 3 2 q11EdgeEndpointPi082P07LogH4 q11EdgeEndpointPi082P07LogH3 q11EdgeEndpointPi082P07LogH4_exact hBridge32
theorem q11EdgeEndpointPi082P07LogH2_exact : hsum (q11EdgeEndpointPi082P07LogY ^ 2) 2 4 = q11EdgeEndpointPi082P07LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge8 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P07LogH2 = N3.frac (6916929172189671412463763614963675983525042088564309452948936600030522912) (34321866428586744204088471067128683980270600677214434644002283869094921435) := by simp only [q11EdgeEndpointPi082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P07LogH3 = N3.frac (995272866332169064882009830970799920132487654261) (6909287669536204038162148712451832424766747104727) := by simp only [q11EdgeEndpointPi082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6909287669536204038162148712451832424766747104727 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6864373285717348840817694213425736796054120135442886928800456773818984287 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10561101030716176759225 : Int) * (995272866332169064882009830970799920132487654261 : Int) * (6864373285717348840817694213425736796054120135442886928800456773818984287 : Int) = (10511177294464514329213880307587837494184390624284504829695965242307725 : Int) * 993499419047655582628281 * 6909287669536204038162148712451832424766747104727 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH3) = N3.frac (10511177294464514329213880307587837494184390624284504829695965242307725) (6864373285717348840817694213425736796054120135442886928800456773818984287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6864373285717348840817694213425736796054120135442886928800456773818984287 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34321866428586744204088471067128683980270600677214434644002283869094921435 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6864373285717348840817694213425736796054120135442886928800456773818984287 + (10511177294464514329213880307587837494184390624284504829695965242307725 : Int) * 5) * (34321866428586744204088471067128683980270600677214434644002283869094921435 : Int) = (6916929172189671412463763614963675983525042088564309452948936600030522912 : Int) * 5 * 6864373285717348840817694213425736796054120135442886928800456773818984287 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH3)) = N3.frac (6916929172189671412463763614963675983525042088564309452948936600030522912) (34321866428586744204088471067128683980270600677214434644002283869094921435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34321866428586744204088471067128683980270600677214434644002283869094921435 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34321866428586744204088471067128683980270600677214434644002283869094921435 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6916929172189671412463763614963675983525042088564309452948936600030522912 : Int) * 34321866428586744204088471067128683980270600677214434644002283869094921435 = (6916929172189671412463763614963675983525042088564309452948936600030522912 : Int) * 34321866428586744204088471067128683980270600677214434644002283869094921435 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH3)) = q11EdgeEndpointPi082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P07LogY ^ 2) 2 3 q11EdgeEndpointPi082P07LogH3 q11EdgeEndpointPi082P07LogH2 q11EdgeEndpointPi082P07LogH3_exact hBridge32
theorem q11EdgeEndpointPi082P07LogH1_exact : hsum (q11EdgeEndpointPi082P07LogY ^ 2) 1 5 = q11EdgeEndpointPi082P07LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge8 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P07LogH1 = N3.frac (2287860368057438219299428902186874974742576510249133831770571635652248701865028027911574754246189) (6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647) := by simp only [q11EdgeEndpointPi082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P07LogH2 = N3.frac (6916929172189671412463763614963675983525042088564309452948936600030522912) (34321866428586744204088471067128683980270600677214434644002283869094921435) := by simp only [q11EdgeEndpointPi082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34321866428586744204088471067128683980270600677214434644002283869094921435 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10561101030716176759225 : Int) * (6916929172189671412463763614963675983525042088564309452948936600030522912 : Int) * (6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 : Int) = (14610077561960626005572053924173065668140748242860761783879492688200011118196329859039653972640 : Int) * 993499419047655582628281 * 34321866428586744204088471067128683980270600677214434644002283869094921435 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH2) = N3.frac (14610077561960626005572053924173065668140748242860761783879492688200011118196329859039653972640) (6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 + (14610077561960626005572053924173065668140748242860761783879492688200011118196329859039653972640 : Int) * 3) * (6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 : Int) = (2287860368057438219299428902186874974742576510249133831770571635652248701865028027911574754246189 : Int) * 3 * 6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH2)) = N3.frac (2287860368057438219299428902186874974742576510249133831770571635652248701865028027911574754246189) (6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2287860368057438219299428902186874974742576510249133831770571635652248701865028027911574754246189 : Int) * 6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 = (2287860368057438219299428902186874974742576510249133831770571635652248701865028027911574754246189 : Int) * 6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH2)) = q11EdgeEndpointPi082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P07LogY ^ 2) 1 4 q11EdgeEndpointPi082P07LogH2 q11EdgeEndpointPi082P07LogH1 q11EdgeEndpointPi082P07LogH2_exact hBridge32
theorem q11EdgeEndpointPi082P07LogH0_exact : hsum (q11EdgeEndpointPi082P07LogY ^ 2) 0 6 = q11EdgeEndpointPi082P07LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge8 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P07LogH0 = N3.frac (6799580853362739936656267537841849221258932084878526840288085828160535830295157564811293634762573924267257457852277761332) (6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807) := by simp only [q11EdgeEndpointPi082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P07LogH1 = N3.frac (2287860368057438219299428902186874974742576510249133831770571635652248701865028027911574754246189) (6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647) := by simp only [q11EdgeEndpointPi082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10561101030716176759225 : Int) * (2287860368057438219299428902186874974742576510249133831770571635652248701865028027911574754246189 : Int) * (6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 : Int) = (24162324491226102300959256269851094389296544401987325041056865489976502824830045370941209872384927973837031445826843525 : Int) * 993499419047655582628281 * 6819750871486432779881570544788105727223307286018819209960076428892146072240495094157605300820647 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH1) = N3.frac (24162324491226102300959256269851094389296544401987325041056865489976502824830045370941209872384927973837031445826843525) (6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 + (24162324491226102300959256269851094389296544401987325041056865489976502824830045370941209872384927973837031445826843525 : Int) * 1) * (6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 : Int) = (6799580853362739936656267537841849221258932084878526840288085828160535830295157564811293634762573924267257457852277761332 : Int) * 1 * 6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH1)) = N3.frac (6799580853362739936656267537841849221258932084878526840288085828160535830295157564811293634762573924267257457852277761332) (6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6799580853362739936656267537841849221258932084878526840288085828160535830295157564811293634762573924267257457852277761332 : Int) * 6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 = (6799580853362739936656267537841849221258932084878526840288085828160535830295157564811293634762573924267257457852277761332 : Int) * 6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P07LogY ^ 2) * q11EdgeEndpointPi082P07LogH1)) = q11EdgeEndpointPi082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P07LogY ^ 2) 0 5 q11EdgeEndpointPi082P07LogH1 q11EdgeEndpointPi082P07LogH0 q11EdgeEndpointPi082P07LogH1_exact hBridge32
theorem q11EdgeEndpointPi082P07LogP0_exact : (q11EdgeEndpointPi082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P07LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P07LogP1_exact : (q11EdgeEndpointPi082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P07LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogP1 = N3.frac (10561101030716176759225) (993499419047655582628281) := by simp only [q11EdgeEndpointPi082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge10 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (10561101030716176759225 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 1 * 993499419047655582628281 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07LogP0 * (q11EdgeEndpointPi082P07LogY ^ 2)) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10561101030716176759225 : Int) * 993499419047655582628281 = (10561101030716176759225 : Int) * 993499419047655582628281 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P07LogP0 * (q11EdgeEndpointPi082P07LogY ^ 2)) = q11EdgeEndpointPi082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P07LogY ^ 2) 0 q11EdgeEndpointPi082P07LogP0 q11EdgeEndpointPi082P07LogP1 q11EdgeEndpointPi082P07LogP0_exact hBridge19
theorem q11EdgeEndpointPi082P07LogP2_exact : (q11EdgeEndpointPi082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P07LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogP2 = N3.frac (111536854980994291119539328153954023622600625) (987041095648029148308878387493118917823821014961) := by simp only [q11EdgeEndpointPi082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P07LogP1 = N3.frac (10561101030716176759225) (993499419047655582628281) := by simp only [q11EdgeEndpointPi082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge10 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge9.trans hBridge8
  have hInt11 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (987041095648029148308878387493118917823821014961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10561101030716176759225 : Int) * (10561101030716176759225 : Int) * (987041095648029148308878387493118917823821014961 : Int) = (111536854980994291119539328153954023622600625 : Int) * 993499419047655582628281 * 993499419047655582628281 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07LogP1 * (q11EdgeEndpointPi082P07LogY ^ 2)) = N3.frac (111536854980994291119539328153954023622600625) (987041095648029148308878387493118917823821014961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (987041095648029148308878387493118917823821014961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (987041095648029148308878387493118917823821014961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (111536854980994291119539328153954023622600625 : Int) * 987041095648029148308878387493118917823821014961 = (111536854980994291119539328153954023622600625 : Int) * 987041095648029148308878387493118917823821014961 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P07LogP1 * (q11EdgeEndpointPi082P07LogY ^ 2)) = q11EdgeEndpointPi082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P07LogY ^ 2) 1 q11EdgeEndpointPi082P07LogP1 q11EdgeEndpointPi082P07LogP2 q11EdgeEndpointPi082P07LogP1_exact hBridge19
theorem q11EdgeEndpointPi082P07LogP3_exact : (q11EdgeEndpointPi082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P07LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogP3 = N3.frac (1177951994102619541701123942074449710565524386473826960078959515625) (980624755102478405831099173346533828007731447920412418400065253402712041) := by simp only [q11EdgeEndpointPi082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P07LogP2 = N3.frac (111536854980994291119539328153954023622600625) (987041095648029148308878387493118917823821014961) := by simp only [q11EdgeEndpointPi082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge10 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge9.trans hBridge8
  have hInt11 : (987041095648029148308878387493118917823821014961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (980624755102478405831099173346533828007731447920412418400065253402712041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (111536854980994291119539328153954023622600625 : Int) * (10561101030716176759225 : Int) * (980624755102478405831099173346533828007731447920412418400065253402712041 : Int) = (1177951994102619541701123942074449710565524386473826960078959515625 : Int) * 987041095648029148308878387493118917823821014961 * 993499419047655582628281 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07LogP2 * (q11EdgeEndpointPi082P07LogY ^ 2)) = N3.frac (1177951994102619541701123942074449710565524386473826960078959515625) (980624755102478405831099173346533828007731447920412418400065253402712041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (980624755102478405831099173346533828007731447920412418400065253402712041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (980624755102478405831099173346533828007731447920412418400065253402712041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1177951994102619541701123942074449710565524386473826960078959515625 : Int) * 980624755102478405831099173346533828007731447920412418400065253402712041 = (1177951994102619541701123942074449710565524386473826960078959515625 : Int) * 980624755102478405831099173346533828007731447920412418400065253402712041 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P07LogP2 * (q11EdgeEndpointPi082P07LogY ^ 2)) = q11EdgeEndpointPi082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P07LogY ^ 2) 2 q11EdgeEndpointPi082P07LogP2 q11EdgeEndpointPi082P07LogP3 q11EdgeEndpointPi082P07LogP2_exact hBridge19
theorem q11EdgeEndpointPi082P07LogP4_exact : (q11EdgeEndpointPi082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P07LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogP4 = N3.frac (12440470019051351009216908392258796863311697497866908473249200039348271269760288250390625) (974250124498061825697367220684015103889043898002688458565725204127449438891499299165372185831521) := by simp only [q11EdgeEndpointPi082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P07LogP3 = N3.frac (1177951994102619541701123942074449710565524386473826960078959515625) (980624755102478405831099173346533828007731447920412418400065253402712041) := by simp only [q11EdgeEndpointPi082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge10 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge9.trans hBridge8
  have hInt11 : (980624755102478405831099173346533828007731447920412418400065253402712041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (974250124498061825697367220684015103889043898002688458565725204127449438891499299165372185831521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1177951994102619541701123942074449710565524386473826960078959515625 : Int) * (10561101030716176759225 : Int) * (974250124498061825697367220684015103889043898002688458565725204127449438891499299165372185831521 : Int) = (12440470019051351009216908392258796863311697497866908473249200039348271269760288250390625 : Int) * 980624755102478405831099173346533828007731447920412418400065253402712041 * 993499419047655582628281 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07LogP3 * (q11EdgeEndpointPi082P07LogY ^ 2)) = N3.frac (12440470019051351009216908392258796863311697497866908473249200039348271269760288250390625) (974250124498061825697367220684015103889043898002688458565725204127449438891499299165372185831521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (974250124498061825697367220684015103889043898002688458565725204127449438891499299165372185831521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (974250124498061825697367220684015103889043898002688458565725204127449438891499299165372185831521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12440470019051351009216908392258796863311697497866908473249200039348271269760288250390625 : Int) * 974250124498061825697367220684015103889043898002688458565725204127449438891499299165372185831521 = (12440470019051351009216908392258796863311697497866908473249200039348271269760288250390625 : Int) * 974250124498061825697367220684015103889043898002688458565725204127449438891499299165372185831521 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P07LogP3 * (q11EdgeEndpointPi082P07LogY ^ 2)) = q11EdgeEndpointPi082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P07LogY ^ 2) 3 q11EdgeEndpointPi082P07LogP3 q11EdgeEndpointPi082P07LogP4 q11EdgeEndpointPi082P07LogP3_exact hBridge19
theorem q11EdgeEndpointPi082P07LogP5_exact : (q11EdgeEndpointPi082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P07LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogP5 = N3.frac (131385060740796918267812201289538922137123547870834796694803717842978372925788975493380426571610353152822265625) (967916932695930547765044040224571160981376505782362787892432708952937046781475359920050346412884142327631489486635845401) := by simp only [q11EdgeEndpointPi082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P07LogP4 = N3.frac (12440470019051351009216908392258796863311697497866908473249200039348271269760288250390625) (974250124498061825697367220684015103889043898002688458565725204127449438891499299165372185831521) := by simp only [q11EdgeEndpointPi082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge10 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge9.trans hBridge8
  have hInt11 : (974250124498061825697367220684015103889043898002688458565725204127449438891499299165372185831521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (967916932695930547765044040224571160981376505782362787892432708952937046781475359920050346412884142327631489486635845401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12440470019051351009216908392258796863311697497866908473249200039348271269760288250390625 : Int) * (10561101030716176759225 : Int) * (967916932695930547765044040224571160981376505782362787892432708952937046781475359920050346412884142327631489486635845401 : Int) = (131385060740796918267812201289538922137123547870834796694803717842978372925788975493380426571610353152822265625 : Int) * 974250124498061825697367220684015103889043898002688458565725204127449438891499299165372185831521 * 993499419047655582628281 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07LogP4 * (q11EdgeEndpointPi082P07LogY ^ 2)) = N3.frac (131385060740796918267812201289538922137123547870834796694803717842978372925788975493380426571610353152822265625) (967916932695930547765044040224571160981376505782362787892432708952937046781475359920050346412884142327631489486635845401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (967916932695930547765044040224571160981376505782362787892432708952937046781475359920050346412884142327631489486635845401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (967916932695930547765044040224571160981376505782362787892432708952937046781475359920050346412884142327631489486635845401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (131385060740796918267812201289538922137123547870834796694803717842978372925788975493380426571610353152822265625 : Int) * 967916932695930547765044040224571160981376505782362787892432708952937046781475359920050346412884142327631489486635845401 = (131385060740796918267812201289538922137123547870834796694803717842978372925788975493380426571610353152822265625 : Int) * 967916932695930547765044040224571160981376505782362787892432708952937046781475359920050346412884142327631489486635845401 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P07LogP4 * (q11EdgeEndpointPi082P07LogY ^ 2)) = q11EdgeEndpointPi082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P07LogY ^ 2) 4 q11EdgeEndpointPi082P07LogP4 q11EdgeEndpointPi082P07LogP5 q11EdgeEndpointPi082P07LogP4_exact hBridge19
theorem q11EdgeEndpointPi082P07LogP6_exact : (q11EdgeEndpointPi082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P07LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082P07LogP6 = N3.frac (1387570900410337823550940969554425781757920653806592431910900753751554540616539621189539811142355608783038957009567105107734619140625) (961624910319795748232326220148977991432056012328344552355077207262944163201805930430778581396510722850351950246904695809226474299799733966385681) := by simp only [q11EdgeEndpointPi082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P07LogP5 = N3.frac (131385060740796918267812201289538922137123547870834796694803717842978372925788975493380426571610353152822265625) (967916932695930547765044040224571160981376505782362787892432708952937046781475359920050346412884142327631489486635845401) := by simp only [q11EdgeEndpointPi082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge10 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge9.trans hBridge8
  have hInt11 : (967916932695930547765044040224571160981376505782362787892432708952937046781475359920050346412884142327631489486635845401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (961624910319795748232326220148977991432056012328344552355077207262944163201805930430778581396510722850351950246904695809226474299799733966385681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (131385060740796918267812201289538922137123547870834796694803717842978372925788975493380426571610353152822265625 : Int) * (10561101030716176759225 : Int) * (961624910319795748232326220148977991432056012328344552355077207262944163201805930430778581396510722850351950246904695809226474299799733966385681 : Int) = (1387570900410337823550940969554425781757920653806592431910900753751554540616539621189539811142355608783038957009567105107734619140625 : Int) * 967916932695930547765044040224571160981376505782362787892432708952937046781475359920050346412884142327631489486635845401 * 993499419047655582628281 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07LogP5 * (q11EdgeEndpointPi082P07LogY ^ 2)) = N3.frac (1387570900410337823550940969554425781757920653806592431910900753751554540616539621189539811142355608783038957009567105107734619140625) (961624910319795748232326220148977991432056012328344552355077207262944163201805930430778581396510722850351950246904695809226474299799733966385681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (961624910319795748232326220148977991432056012328344552355077207262944163201805930430778581396510722850351950246904695809226474299799733966385681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (961624910319795748232326220148977991432056012328344552355077207262944163201805930430778581396510722850351950246904695809226474299799733966385681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1387570900410337823550940969554425781757920653806592431910900753751554540616539621189539811142355608783038957009567105107734619140625 : Int) * 961624910319795748232326220148977991432056012328344552355077207262944163201805930430778581396510722850351950246904695809226474299799733966385681 = (1387570900410337823550940969554425781757920653806592431910900753751554540616539621189539811142355608783038957009567105107734619140625 : Int) * 961624910319795748232326220148977991432056012328344552355077207262944163201805930430778581396510722850351950246904695809226474299799733966385681 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P07LogP5 * (q11EdgeEndpointPi082P07LogY ^ 2)) = q11EdgeEndpointPi082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P07LogY ^ 2) 5 q11EdgeEndpointPi082P07LogP5 q11EdgeEndpointPi082P07LogP6 q11EdgeEndpointPi082P07LogP5_exact hBridge19
def q11EdgeEndpointPi082P07LogPositive : QI := ⟨((267294607191 : Rat) / 549755813888), ((534589214385 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082P07LogPositive_exact : logPos q11EdgeEndpointPi082P07LogArgument q11EdgeEndpointPi082P07LogK = q11EdgeEndpointPi082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082P07LogArgument q11EdgeEndpointPi082P07LogK q11EdgeEndpointPi082P07LogDown q11EdgeEndpointPi082P07LogUp q11EdgeEndpointPi082P07LogY q11EdgeEndpointPi082P07LogH0 q11EdgeEndpointPi082P07LogP6 q11EdgeEndpointPi082P07LogPositive
    q11EdgeEndpointPi082P07LogDown_exact q11EdgeEndpointPi082P07LogUp_exact q11EdgeEndpointPi082P07LogY_exact q11EdgeEndpointPi082P07LogH0_exact q11EdgeEndpointPi082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P07LogDown = N3.frac (446988596203) (549755813888) := by simp only [q11EdgeEndpointPi082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P07LogUp = N3.frac (893977192407) (1099511627776) := by simp only [q11EdgeEndpointPi082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P07LogY = N3.frac (-102767217685) (996744410091) := by simp only [q11EdgeEndpointPi082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P07LogH0 = N3.frac (6799580853362739936656267537841849221258932084878526840288085828160535830295157564811293634762573924267257457852277761332) (6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807) := by simp only [q11EdgeEndpointPi082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082P07LogP6 = N3.frac (1387570900410337823550940969554425781757920653806592431910900753751554540616539621189539811142355608783038957009567105107734619140625) (961624910319795748232326220148977991432056012328344552355077207262944163201805930430778581396510722850351950246904695809226474299799733966385681) := by simp only [q11EdgeEndpointPi082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (446988596203 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (996744410091 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-102767217685 : Int) * 1 < (0 : Int) * 996744410091 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpointPi082P07LogY) = N3.frac (102767217685) (996744410091) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102767217685) (996744410091))
  have hInt18 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-102767217685 : Int) * (6799580853362739936656267537841849221258932084878526840288085828160535830295157564811293634762573924267257457852277761332 : Int) * (6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437 : Int) = (-698774005724286759338397757080992294024064403317342464578000944414537288798184675264336708910100317766077951289044741271890119556420 : Int) * 996744410091 * 6775418528871513834355308281571998126869635540476539515247028962670559327470327519440352424890188996293420426406450917807 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogH0) = N3.frac (-698774005724286759338397757080992294024064403317342464578000944414537288798184675264336708910100317766077951289044741271890119556420) (6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-698774005724286759338397757080992294024064403317342464578000944414537288798184675264336708910100317766077951289044741271890119556420 : Int) * (6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437 : Int) = (-1397548011448573518676795514161984588048128806634684929156001888829074577596369350528673417820200635532155902578089482543780239112840 : Int) * 1 * 6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogH0)) = N3.frac (-1397548011448573518676795514161984588048128806634684929156001888829074577596369350528673417820200635532155902578089482543780239112840) (6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (961624910319795748232326220148977991432056012328344552355077207262944163201805930430778581396510722850351950246904695809226474299799733966385681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (958494253965515591231439954319064866206486722315485614235754895722063020674455681913091782623902907413230048720582402823065242000973658111763831231734306971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (102767217685 : Int) * (1387570900410337823550940969554425781757920653806592431910900753751554540616539621189539811142355608783038957009567105107734619140625 : Int) * (958494253965515591231439954319064866206486722315485614235754895722063020674455681913091782623902907413230048720582402823065242000973658111763831231734306971 : Int) = (142596800775840642937248670304784631769092533802699608338261078285216585882690101362212876416640247371487262430837539318221838982435177001953125 : Int) * 996744410091 * 961624910319795748232326220148977991432056012328344552355077207262944163201805930430778581396510722850351950246904695809226474299799733966385681 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpointPi082P07LogY) * q11EdgeEndpointPi082P07LogP6) = N3.frac (142596800775840642937248670304784631769092533802699608338261078285216585882690101362212876416640247371487262430837539318221838982435177001953125) (958494253965515591231439954319064866206486722315485614235754895722063020674455681913091782623902907413230048720582402823065242000973658111763831231734306971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (996744410091 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-102767217685 : Int) * (-102767217685 : Int) * (993499419047655582628281 : Int) = (10561101030716176759225 : Int) * 996744410091 * 996744410091 := by decide +kernel
  have hBridge37 : (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) = N3.frac (10561101030716176759225) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpointPi082P07LogY ^ 2) = (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogY) := pow_two q11EdgeEndpointPi082P07LogY
  have hBridge39 : (q11EdgeEndpointPi082P07LogY ^ 2) = N3.frac (10561101030716176759225) (993499419047655582628281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 993499419047655582628281 - (10561101030716176759225 : Int) * 1) * (993499419047655582628281 : Int) = (982938318016939405869056 : Int) * 1 * 993499419047655582628281 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpointPi082P07LogY ^ 2)) = N3.frac (982938318016939405869056) (993499419047655582628281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (958494253965515591231439954319064866206486722315485614235754895722063020674455681913091782623902907413230048720582402823065242000973658111763831231734306971 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (993499419047655582628281 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (948305264964199247838263446360053310366188951997464834021075593665146314082225182829506626150333439582430605491975510693318642407747919136793625099549802496 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (982938318016939405869056 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (142596800775840642937248670304784631769092533802699608338261078285216585882690101362212876416640247371487262430837539318221838982435177001953125 : Int) * 993499419047655582628281 * (948305264964199247838263446360053310366188951997464834021075593665146314082225182829506626150333439582430605491975510693318642407747919136793625099549802496 : Int) = (142596800775840642937248670304784631769092533802699608338261078285216585882690101362212876416640247371487262430837539318221838982435177001953125 : Int) * 958494253965515591231439954319064866206486722315485614235754895722063020674455681913091782623902907413230048720582402823065242000973658111763831231734306971 * (982938318016939405869056 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpointPi082P07LogY) * q11EdgeEndpointPi082P07LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P07LogY ^ 2))) = N3.frac (142596800775840642937248670304784631769092533802699608338261078285216585882690101362212876416640247371487262430837539318221838982435177001953125) (948305264964199247838263446360053310366188951997464834021075593665146314082225182829506626150333439582430605491975510693318642407747919136793625099549802496) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (948305264964199247838263446360053310366188951997464834021075593665146314082225182829506626150333439582430605491975510693318642407747919136793625099549802496 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (474152632482099623919131723180026655183094475998732417010537796832573157041112591414753313075166719791215302745987755346659321203873959568396812549774901248 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (142596800775840642937248670304784631769092533802699608338261078285216585882690101362212876416640247371487262430837539318221838982435177001953125 : Int) * (474152632482099623919131723180026655183094475998732417010537796832573157041112591414753313075166719791215302745987755346659321203873959568396812549774901248 : Int) = (142596800775840642937248670304784631769092533802699608338261078285216585882690101362212876416640247371487262430837539318221838982435177001953125 : Int) * 1 * 948305264964199247838263446360053310366188951997464834021075593665146314082225182829506626150333439582430605491975510693318642407747919136793625099549802496 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpointPi082P07LogY) * q11EdgeEndpointPi082P07LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P07LogY ^ 2)))) = N3.frac (142596800775840642937248670304784631769092533802699608338261078285216585882690101362212876416640247371487262430837539318221838982435177001953125) (474152632482099623919131723180026655183094475998732417010537796832573157041112591414753313075166719791215302745987755346659321203873959568396812549774901248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeEndpointPi082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeEndpointPi082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeEndpointPi082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpointPi082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((893977192407 : Int) * 549755813888 - (446988596203 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeEndpointPi082P07LogUp - q11EdgeEndpointPi082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (893977192406 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (446988596203 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (893977192406 : Int) = (1 : Int) * 1099511627776 * (446988596203 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P07LogUp - q11EdgeEndpointPi082P07LogDown) / q11EdgeEndpointPi082P07LogDown) = N3.frac (1) (893977192406) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (474152632482099623919131723180026655183094475998732417010537796832573157041112591414753313075166719791215302745987755346659321203873959568396812549774901248 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3319068427374697367433922062260186586281661331991126919073764577828012099287788139903273191526167038538507119221914287426615248427117716978777687848424308736 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1397548011448573518676795514161984588048128806634684929156001888829074577596369350528673417820200635532155902578089482543780239112840 : Int) * 474152632482099623919131723180026655183094475998732417010537796832573157041112591414753313075166719791215302745987755346659321203873959568396812549774901248 - (142596800775840642937248670304784631769092533802699608338261078285216585882690101362212876416640247371487262430837539318221838982435177001953125 : Int) * 6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437) * (3319068427374697367433922062260186586281661331991126919073764577828012099287788139903273191526167038538507119221914287426615248427117716978777687848424308736 : Int) = (-686851745861587793072896122732020301532985955990937415848146846984145889931683926030556692284176372406289361400384412084524758543810762295885404710337811395 : Int) * 6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437 * 474152632482099623919131723180026655183094475998732417010537796832573157041112591414753313075166719791215302745987755346659321203873959568396812549774901248 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P07LogY) * q11EdgeEndpointPi082P07LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P07LogY ^ 2))))) = N3.frac (-686851745861587793072896122732020301532985955990937415848146846984145889931683926030556692284176372406289361400384412084524758543810762295885404710337811395) (3319068427374697367433922062260186586281661331991126919073764577828012099287788139903273191526167038538507119221914287426615248427117716978777687848424308736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpointPi082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3319068427374697367433922062260186586281661331991126919073764577828012099287788139903273191526167038538507119221914287426615248427117716978777687848424308736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1582655156791065868107758551721661847248869577403605899369127549089437532085317678405415149462779540318730887995679038728053688252982004632366985248768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-686851745861587793072896122732020301532985955990937415848146846984145889931683926030556692284176372406289361400384412084524758543810762295885404710337811395 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3319068427374697367433922062260186586281661331991126919073764577828012099287788139903273191526167038538507119221914287426615248427117716978777687848424308736) * (1582655156791065868107758551721661847248869577403605899369127549089437532085317678405415149462779540318730887995679038728053688252982004632366985248768000000000000000000000 : Int) = (769496525124890941648421908124892847765024756626793773262261011848692058217261812365800308475240420458712041160907842058618145851418717726481066739979778525137689128438881 : Int) * 3319068427374697367433922062260186586281661331991126919073764577828012099287788139903273191526167038538507119221914287426615248427117716978777687848424308736 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P07LogY) * q11EdgeEndpointPi082P07LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P07LogY ^ 2))))) + ((q11EdgeEndpointPi082P07LogK : Rat) * L2.lo)) = N3.frac (769496525124890941648421908124892847765024756626793773262261011848692058217261812365800308475240420458712041160907842058618145851418717726481066739979778525137689128438881) (1582655156791065868107758551721661847248869577403605899369127549089437532085317678405415149462779540318730887995679038728053688252982004632366985248768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (474152632482099623919131723180026655183094475998732417010537796832573157041112591414753313075166719791215302745987755346659321203873959568396812549774901248 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1106356142458232455811307354086728862093887110663708973024588192609337366429262713301091063842055679512835706407304762475538416142372572326259229282808102912 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1397548011448573518676795514161984588048128806634684929156001888829074577596369350528673417820200635532155902578089482543780239112840 : Int) * 474152632482099623919131723180026655183094475998732417010537796832573157041112591414753313075166719791215302745987755346659321203873959568396812549774901248 + (142596800775840642937248670304784631769092533802699608338261078285216585882690101362212876416640247371487262430837539318221838982435177001953125 : Int) * 6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437) * (1106356142458232455811307354086728862093887110663708973024588192609337366429262713301091063842055679512835706407304762475538416142372572326259229282808102912 : Int) = (-228950581953197145954011451243632940049572990382056706791636350822470078278563631276066343621701797378818799312394530136831010997785218850043770744103489215 : Int) * 6753360544679668108758627242409928199110831853252456332149950983537458316832429294671137412208312816563984728463147599066483742390437 * 474152632482099623919131723180026655183094475998732417010537796832573157041112591414753313075166719791215302745987755346659321203873959568396812549774901248 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P07LogY) * q11EdgeEndpointPi082P07LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P07LogY ^ 2))))) = N3.frac (-228950581953197145954011451243632940049572990382056706791636350822470078278563631276066343621701797378818799312394530136831010997785218850043770744103489215) (1106356142458232455811307354086728862093887110663708973024588192609337366429262713301091063842055679512835706407304762475538416142372572326259229282808102912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1106356142458232455811307354086728862093887110663708973024588192609337366429262713301091063842055679512835706407304762475538416142372572326259229282808102912 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (893977192406 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1106356142458232455811307354086728862093887110663708973024588192609337366429262713301091063842055679512835706407304762475538416142372572326259229282808102912 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-228950581953197145954011451243632940049572990382056706791636350822470078278563631276066343621701797378818799312394530136831010997785218850043770744103489215 : Int) * 893977192406 + (1 : Int) * 1106356142458232455811307354086728862093887110663708973024588192609337366429262713301091063842055679512835706407304762475538416142372572326259229282808102912) * (1106356142458232455811307354086728862093887110663708973024588192609337366429262713301091063842055679512835706407304762475538416142372572326259229282808102912 : Int) = (-228950581951959579546438291933840834442575430666178767630502510985531319757292317447297981376033749069035043592438051779489457535205529557103712470902492863 : Int) * 1106356142458232455811307354086728862093887110663708973024588192609337366429262713301091063842055679512835706407304762475538416142372572326259229282808102912 * 893977192406 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P07LogY) * q11EdgeEndpointPi082P07LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P07LogY ^ 2))))) + ((q11EdgeEndpointPi082P07LogUp - q11EdgeEndpointPi082P07LogDown) / q11EdgeEndpointPi082P07LogDown)) = N3.frac (-228950581951959579546438291933840834442575430666178767630502510985531319757292317447297981376033749069035043592438051779489457535205529557103712470902492863) (1106356142458232455811307354086728862093887110663708973024588192609337366429262713301091063842055679512835706407304762475538416142372572326259229282808102912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpointPi082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1106356142458232455811307354086728862093887110663708973024588192609337366429262713301091063842055679512835706407304762475538416142372572326259229282808102912 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (527551718930355289369252850573887282416289859134535299789709183029812510695105892801805049820926513439576962665226346242684562750994001544122328416256000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-228950581951959579546438291933840834442575430666178767630502510985531319757292317447297981376033749069035043592438051779489457535205529557103712470902492863 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1106356142458232455811307354086728862093887110663708973024588192609337366429262713301091063842055679512835706407304762475538416142372572326259229282808102912) * (527551718930355289369252850573887282416289859134535299789709183029812510695105892801805049820926513439576962665226346242684562750994001544122328416256000000000000000000000 : Int) = (256498841709204410314046798837313299345781133089710094885415741742460140363904282664148586396349320663597802855058769635122625806492257854068454841286265534802807604302133 : Int) * 1106356142458232455811307354086728862093887110663708973024588192609337366429262713301091063842055679512835706407304762475538416142372572326259229282808102912 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P07LogY) * q11EdgeEndpointPi082P07LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P07LogY ^ 2))))) + ((q11EdgeEndpointPi082P07LogUp - q11EdgeEndpointPi082P07LogDown) / q11EdgeEndpointPi082P07LogDown)) + ((q11EdgeEndpointPi082P07LogK : Rat) * L2.hi)) = N3.frac (256498841709204410314046798837313299345781133089710094885415741742460140363904282664148586396349320663597802855058769635122625806492257854068454841286265534802807604302133) (527551718930355289369252850573887282416289859134535299789709183029812510695105892801805049820926513439576962665226346242684562750994001544122328416256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1582655156791065868107758551721661847248869577403605899369127549089437532085317678405415149462779540318730887995679038728053688252982004632366985248768000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (534589214382 : Int) * 1582655156791065868107758551721661847248869577403605899369127549089437532085317678405415149462779540318730887995679038728053688252982004632366985248768000000000000000000000 ≤ (769496525124890941648421908124892847765024756626793773262261011848692058217261812365800308475240420458712041160907842058618145851418717726481066739979778525137689128438881 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (769496525124890941648421908124892847765024756626793773262261011848692058217261812365800308475240420458712041160907842058618145851418717726481066739979778525137689128438881 : Int) * 1099511627776 < ((534589214382 : Int)+1) * 1582655156791065868107758551721661847248869577403605899369127549089437532085317678405415149462779540318730887995679038728053688252982004632366985248768000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P07LogY) * q11EdgeEndpointPi082P07LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P07LogY ^ 2))))) + ((q11EdgeEndpointPi082P07LogK : Rat) * L2.lo))) = N3.frac (534589214382) 1099511627776 := root129_rdn_cert (534589214382 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (527551718930355289369252850573887282416289859134535299789709183029812510695105892801805049820926513439576962665226346242684562750994001544122328416256000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((534589214385 : Int)-1) * 527551718930355289369252850573887282416289859134535299789709183029812510695105892801805049820926513439576962665226346242684562750994001544122328416256000000000000000000000 < (256498841709204410314046798837313299345781133089710094885415741742460140363904282664148586396349320663597802855058769635122625806492257854068454841286265534802807604302133 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (256498841709204410314046798837313299345781133089710094885415741742460140363904282664148586396349320663597802855058769635122625806492257854068454841286265534802807604302133 : Int) * 1099511627776 ≤ (534589214385 : Int) * 527551718930355289369252850573887282416289859134535299789709183029812510695105892801805049820926513439576962665226346242684562750994001544122328416256000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P07LogY) * q11EdgeEndpointPi082P07LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P07LogY ^ 2))))) + ((q11EdgeEndpointPi082P07LogUp - q11EdgeEndpointPi082P07LogDown) / q11EdgeEndpointPi082P07LogDown)) + ((q11EdgeEndpointPi082P07LogK : Rat) * L2.hi))) = N3.frac (534589214385) 1099511627776 := root129_rup_cert (534589214385 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpointPi082P07LogPositive.lo = N3.frac (267294607191) (549755813888) := by simp only [q11EdgeEndpointPi082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpointPi082P07LogPositive.hi = N3.frac (534589214385) (1099511627776) := by simp only [q11EdgeEndpointPi082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (534589214382 : Int) * 549755813888 = (267294607191 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P07LogY) * q11EdgeEndpointPi082P07LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P07LogY ^ 2))))) + ((q11EdgeEndpointPi082P07LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (534589214385 : Int) * 1099511627776 = (534589214385 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P07LogY * q11EdgeEndpointPi082P07LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P07LogY) * q11EdgeEndpointPi082P07LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P07LogY ^ 2))))) + ((q11EdgeEndpointPi082P07LogUp - q11EdgeEndpointPi082P07LogDown) / q11EdgeEndpointPi082P07LogDown)) + ((q11EdgeEndpointPi082P07LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpointPi082P07LogValue : QI := ⟨((267294607191 : Rat) / 549755813888), ((534589214385 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082P07LogValue_exact : logI q11EdgeEndpointPi082P07LogArgument = q11EdgeEndpointPi082P07LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082P07LogArgument q11EdgeEndpointPi082P07LogK q11EdgeEndpointPi082P07LogPositive q11EdgeEndpointPi082P07LogValue q11EdgeEndpointPi082P07LogK_exact q11EdgeEndpointPi082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P07LogArgument = N3.frac (635209) (390625) := by simp only [q11EdgeEndpointPi082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (390625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 390625 < (635209 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P07LogPositive.lo = N3.frac (267294607191) (549755813888) := by simp only [q11EdgeEndpointPi082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P07LogPositive.hi = N3.frac (534589214385) (1099511627776) := by simp only [q11EdgeEndpointPi082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P07LogValue.lo = N3.frac (267294607191) (549755813888) := by simp only [q11EdgeEndpointPi082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P07LogValue.hi = N3.frac (534589214385) (1099511627776) := by simp only [q11EdgeEndpointPi082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (267294607191 : Int) * 549755813888 = (267294607191 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P07LogPositive.lo = q11EdgeEndpointPi082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (534589214385 : Int) * 1099511627776 = (534589214385 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P07LogPositive.hi = q11EdgeEndpointPi082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082P07AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082P07AtanArgument = q11EdgeEndpointPi082P07AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P07AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P07AtanArgument = q11EdgeEndpointPi082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P07AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082P07AtanMagnitude = q11EdgeEndpointPi082P07AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P07AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P07AtanMagnitude = q11EdgeEndpointPi082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P07AtanIndex_exact : atIdx q11EdgeEndpointPi082P07AtanReduced = q11EdgeEndpointPi082P07AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082P07AtanIndex]
theorem q11EdgeEndpointPi082P07AtanRatio_exact : (q11EdgeEndpointPi082P07AtanReduced - (q11EdgeEndpointPi082P07AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082P07AtanReduced * ((q11EdgeEndpointPi082P07AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082P07AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P07AtanReduced - ((q11EdgeEndpointPi082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P07AtanReduced * ((q11EdgeEndpointPi082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082P07AtanReduced * ((q11EdgeEndpointPi082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P07AtanReduced - ((q11EdgeEndpointPi082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P07AtanReduced * ((q11EdgeEndpointPi082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082P07AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P07AtanReduced - ((q11EdgeEndpointPi082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P07AtanReduced * ((q11EdgeEndpointPi082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082P07AtanDown_exact : rdn q11EdgeEndpointPi082P07AtanRatio = q11EdgeEndpointPi082P07AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082P07AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082P07AtanRatio) = q11EdgeEndpointPi082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082P07AtanUp_exact : rup q11EdgeEndpointPi082P07AtanRatio = q11EdgeEndpointPi082P07AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082P07AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P07AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082P07AtanRatio) = q11EdgeEndpointPi082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082P07AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082P07AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082P07AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082P07AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P07AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P07AtanH6_exact : hsum (-q11EdgeEndpointPi082P07AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082P07AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082P07AtanH5_exact : hsum (-q11EdgeEndpointPi082P07AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082P07AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH6)) = q11EdgeEndpointPi082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P07AtanDown ^ 2) 5 0 q11EdgeEndpointPi082P07AtanH6 q11EdgeEndpointPi082P07AtanH5 q11EdgeEndpointPi082P07AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082P07AtanH4_exact : hsum (-q11EdgeEndpointPi082P07AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082P07AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P07AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH5)) = q11EdgeEndpointPi082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P07AtanDown ^ 2) 4 1 q11EdgeEndpointPi082P07AtanH5 q11EdgeEndpointPi082P07AtanH4 q11EdgeEndpointPi082P07AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082P07AtanH3_exact : hsum (-q11EdgeEndpointPi082P07AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082P07AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P07AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P07AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH4)) = q11EdgeEndpointPi082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P07AtanDown ^ 2) 3 2 q11EdgeEndpointPi082P07AtanH4 q11EdgeEndpointPi082P07AtanH3 q11EdgeEndpointPi082P07AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082P07AtanH2_exact : hsum (-q11EdgeEndpointPi082P07AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082P07AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P07AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P07AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH3)) = q11EdgeEndpointPi082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P07AtanDown ^ 2) 2 3 q11EdgeEndpointPi082P07AtanH3 q11EdgeEndpointPi082P07AtanH2 q11EdgeEndpointPi082P07AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082P07AtanH1_exact : hsum (-q11EdgeEndpointPi082P07AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082P07AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P07AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P07AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH2)) = q11EdgeEndpointPi082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P07AtanDown ^ 2) 1 4 q11EdgeEndpointPi082P07AtanH2 q11EdgeEndpointPi082P07AtanH1 q11EdgeEndpointPi082P07AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082P07AtanH0_exact : hsum (-q11EdgeEndpointPi082P07AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082P07AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P07AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P07AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P07AtanDown ^ 2)) * q11EdgeEndpointPi082P07AtanH1)) = q11EdgeEndpointPi082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P07AtanDown ^ 2) 0 5 q11EdgeEndpointPi082P07AtanH1 q11EdgeEndpointPi082P07AtanH0 q11EdgeEndpointPi082P07AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082P07AtanP0_exact : (q11EdgeEndpointPi082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P07AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P07AtanP1_exact : (q11EdgeEndpointPi082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P07AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07AtanP0 * (q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P07AtanP0 * (q11EdgeEndpointPi082P07AtanDown ^ 2)) = q11EdgeEndpointPi082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P07AtanDown ^ 2) 0 q11EdgeEndpointPi082P07AtanP0 q11EdgeEndpointPi082P07AtanP1 q11EdgeEndpointPi082P07AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082P07AtanP2_exact : (q11EdgeEndpointPi082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P07AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P07AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07AtanP1 * (q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P07AtanP1 * (q11EdgeEndpointPi082P07AtanDown ^ 2)) = q11EdgeEndpointPi082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P07AtanDown ^ 2) 1 q11EdgeEndpointPi082P07AtanP1 q11EdgeEndpointPi082P07AtanP2 q11EdgeEndpointPi082P07AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082P07AtanP3_exact : (q11EdgeEndpointPi082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P07AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P07AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07AtanP2 * (q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P07AtanP2 * (q11EdgeEndpointPi082P07AtanDown ^ 2)) = q11EdgeEndpointPi082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P07AtanDown ^ 2) 2 q11EdgeEndpointPi082P07AtanP2 q11EdgeEndpointPi082P07AtanP3 q11EdgeEndpointPi082P07AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082P07AtanP4_exact : (q11EdgeEndpointPi082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P07AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P07AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07AtanP3 * (q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P07AtanP3 * (q11EdgeEndpointPi082P07AtanDown ^ 2)) = q11EdgeEndpointPi082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P07AtanDown ^ 2) 3 q11EdgeEndpointPi082P07AtanP3 q11EdgeEndpointPi082P07AtanP4 q11EdgeEndpointPi082P07AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082P07AtanP5_exact : (q11EdgeEndpointPi082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P07AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P07AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07AtanP4 * (q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P07AtanP4 * (q11EdgeEndpointPi082P07AtanDown ^ 2)) = q11EdgeEndpointPi082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P07AtanDown ^ 2) 4 q11EdgeEndpointPi082P07AtanP4 q11EdgeEndpointPi082P07AtanP5 q11EdgeEndpointPi082P07AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082P07AtanP6_exact : (q11EdgeEndpointPi082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P07AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082P07AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P07AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanDown) := pow_two q11EdgeEndpointPi082P07AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P07AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P07AtanP5 * (q11EdgeEndpointPi082P07AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P07AtanP5 * (q11EdgeEndpointPi082P07AtanDown ^ 2)) = q11EdgeEndpointPi082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P07AtanDown ^ 2) 5 q11EdgeEndpointPi082P07AtanP5 q11EdgeEndpointPi082P07AtanP6 q11EdgeEndpointPi082P07AtanP5_exact hBridge19
def q11EdgeEndpointPi082P07AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P07AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P07AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P07AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082P07AtanSeries_exact : atser q11EdgeEndpointPi082P07AtanRatio = q11EdgeEndpointPi082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082P07AtanRatio q11EdgeEndpointPi082P07AtanDown q11EdgeEndpointPi082P07AtanUp q11EdgeEndpointPi082P07AtanH0 q11EdgeEndpointPi082P07AtanP6 q11EdgeEndpointPi082P07AtanSeries
    q11EdgeEndpointPi082P07AtanDown_exact q11EdgeEndpointPi082P07AtanUp_exact q11EdgeEndpointPi082P07AtanH0_exact q11EdgeEndpointPi082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P07AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P07AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P07AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P07AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanH0) - ((q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanH0) + ((q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P07AtanUp - q11EdgeEndpointPi082P07AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanH0) + ((q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P07AtanUp - q11EdgeEndpointPi082P07AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082P07AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082P07AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanH0) - ((q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanH0) + ((q11EdgeEndpointPi082P07AtanDown * q11EdgeEndpointPi082P07AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P07AtanUp - q11EdgeEndpointPi082P07AtanDown)) = q11EdgeEndpointPi082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082P07AtanShifted_exact : atanS q11EdgeEndpointPi082P07AtanReduced = q11EdgeEndpointPi082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082P07AtanReduced q11EdgeEndpointPi082P07AtanRatio q11EdgeEndpointPi082P07AtanIndex q11EdgeEndpointPi082P07AtanSeries q11EdgeEndpointPi082P07AtanShifted
    q11EdgeEndpointPi082P07AtanIndex_exact q11EdgeEndpointPi082P07AtanRatio_exact q11EdgeEndpointPi082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P07AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P07AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082P07AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082P07AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082P07AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082P07AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082P07AtanSeries.lo) = q11EdgeEndpointPi082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082P07AtanSeries.hi) = q11EdgeEndpointPi082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082P07AtanPositive_exact : atanP q11EdgeEndpointPi082P07AtanMagnitude = q11EdgeEndpointPi082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082P07AtanMagnitude q11EdgeEndpointPi082P07AtanReduced q11EdgeEndpointPi082P07AtanShifted q11EdgeEndpointPi082P07AtanPositive
    q11EdgeEndpointPi082P07AtanReduced_exact q11EdgeEndpointPi082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P07AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P07AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P07AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P07AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P07AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P07AtanShifted.lo = q11EdgeEndpointPi082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P07AtanShifted.hi = q11EdgeEndpointPi082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082P07AtanValue_exact : atanI q11EdgeEndpointPi082P07AtanArgument = q11EdgeEndpointPi082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082P07AtanArgument q11EdgeEndpointPi082P07AtanMagnitude q11EdgeEndpointPi082P07AtanPositive q11EdgeEndpointPi082P07AtanValue
    q11EdgeEndpointPi082P07AtanMagnitude_exact q11EdgeEndpointPi082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P07AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P07AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P07AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082P07AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082P07AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082P07AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082P07AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082P07AtanPositive.lo) = q11EdgeEndpointPi082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082P07AtanPositive.hi) = q11EdgeEndpointPi082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082P07 : EV := ⟨⟨((132655393081 : Rat) / 137438953472), ((530621572325 : Rat) / 549755813888)⟩, ⟨((267294607191 : Rat) / 1099511627776), ((534589214385 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082P07AtU_exact : edge q11EdgeEndpointPi082P07U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P07 := by
  refine q11Edge082_exact q11EdgeEndpointPi082P07U q11EdgeEndpointPi082Y q11EdgeEndpointPi082P07LogArgument q11EdgeEndpointPi082P07AtanArgument q11EdgeEndpointPi082P07LogValue q11EdgeEndpointPi082P07AtanValue q11EdgeEndpointPi082P07
    q11EdgeEndpointPi082P07LogArgument_exact q11EdgeEndpointPi082P07AtanArgument_exact q11EdgeEndpointPi082P07LogValue_exact q11EdgeEndpointPi082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P07U = N3.frac (-797) (625) := by simp only [q11EdgeEndpointPi082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-797 : Int) * 1 < (0 : Int) * 625 := by decide +kernel
  have hBridge19 : q11EdgeEndpointPi082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082P07LogValue.lo = N3.frac (267294607191) (549755813888) := by simp only [q11EdgeEndpointPi082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082P07LogValue.hi = N3.frac (534589214385) (1099511627776) := by simp only [q11EdgeEndpointPi082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (267294607191 : Int) * (1099511627776 : Int) = (267294607191 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.lo) = N3.frac (267294607191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (534589214385 : Int) * (2199023255552 : Int) = (534589214385 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.hi) = N3.frac (534589214385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082P07AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082P07AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((534589214385 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1664434041167 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1664434041167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-797 : Int) * (-1664434041167 : Int) * (1374389534720000 : Int) = (1326553930810099 : Int) * 625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.hi) - (1 : Rat))) = N3.frac (1326553930810099) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P07AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1326553930810099 : Int) * 1 + (0 : Int) * 1374389534720000) * (1374389534720000 : Int) = (1326553930810099 : Int) * 1374389534720000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P07AtanValue.lo)) = N3.frac (1326553930810099) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((267294607191 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-832217020585 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.lo) - (1 : Rat)) = N3.frac (-832217020585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (137438953472000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-797 : Int) * (-832217020585 : Int) * (137438953472000 : Int) = (132655393081249 : Int) * 625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.lo) - (1 : Rat))) = N3.frac (132655393081249) (137438953472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P07AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137438953472000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (137438953472000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((132655393081249 : Int) * 1 + (0 : Int) * 137438953472000) * (137438953472000 : Int) = (132655393081249 : Int) * 137438953472000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P07AtanValue.hi)) = N3.frac (132655393081249) (137438953472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374389534720000 : Nat) := by decide +kernel
  have hInt79 : (1061243144648 : Int) * 1374389534720000 ≤ (1326553930810099 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1326553930810099 : Int) * 1099511627776 < ((1061243144648 : Int)+1) * 1374389534720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P07AtanValue.lo))) = N3.frac (1061243144648) 1099511627776 := root129_rdn_cert (1061243144648 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137438953472000 : Nat) := by decide +kernel
  have hInt83 : ((1061243144650 : Int)-1) * 137438953472000 < (132655393081249 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (132655393081249 : Int) * 1099511627776 ≤ (1061243144650 : Int) * 137438953472000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P07AtanValue.hi))) = N3.frac (1061243144650) 1099511627776 := root129_rup_cert (1061243144650 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082P07.g.lo = N3.frac (132655393081) (137438953472) := by simp only [q11EdgeEndpointPi082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1061243144648 : Int) * 137438953472 = (132655393081 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P07AtanValue.lo))) = q11EdgeEndpointPi082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082P07.g.hi = N3.frac (530621572325) (549755813888) := by simp only [q11EdgeEndpointPi082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1061243144650 : Int) * 549755813888 = (530621572325 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P07AtanValue.hi))) = q11EdgeEndpointPi082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082P07.l.lo = N3.frac (267294607191) (1099511627776) := by simp only [q11EdgeEndpointPi082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (267294607191 : Int) * 1099511627776 = (267294607191 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.lo) = q11EdgeEndpointPi082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082P07.l.hi = N3.frac (534589214385) (2199023255552) := by simp only [q11EdgeEndpointPi082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (534589214385 : Int) * 2199023255552 = (534589214385 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P07LogValue.hi) = q11EdgeEndpointPi082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082P07.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082P07AtanValue.lo = q11EdgeEndpointPi082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082P07.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082P07AtanValue.hi = q11EdgeEndpointPi082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082P07_exact : edge (q11EdgeEndpointPi082X - pinnedEdge 7) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P07 := by
  rw [q11EdgeEndpointPi082P07U_exact]
  exact q11EdgeEndpointPi082P07AtU_exact

end Li2Lean.P0.Q11Data
end
