/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G031.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
private theorem root158_natMulPowRatCast (m k : Nat) :
    (((m * 2 ^ k : Nat) : Int) : Rat) = (m : Rat) * (2 : Rat) ^ k := by
  norm_num [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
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

def q11EdgeS005G031082F04U : Rat := ((2030509169696891875861 : Rat) / 455325664616049445000)
def q11EdgeS005G031082F04LogArgument : Rat := ((4167603220443630485181580466284063434491321 : Rat) / 207321460858047141582429878684808025000000)
def q11EdgeS005G031082F04AtanArgument : Rat := ((2030509169696891875861 : Rat) / 211271702365625000000)
theorem q11EdgeS005G031082F04U_exact : q11EdgeS005G031082X + frequencyEdge 4 = q11EdgeS005G031082F04U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 2 + (9 : Int) * 455325664616049445000) * (455325664616049445000 : Int) = (2030509169696891875861 : Int) * 455325664616049445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X + frequencyEdge 4) = N3.frac (2030509169696891875861) (455325664616049445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082F04U = N3.frac (2030509169696891875861) (455325664616049445000) := by simp only [q11EdgeS005G031082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2030509169696891875861 : Int) * 455325664616049445000 = (2030509169696891875861 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X + frequencyEdge 4) = q11EdgeS005G031082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082F04LogArgument_exact : q11EdgeS005G031082F04U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082F04LogArgument := by
  have hBridge1 : q11EdgeS005G031082F04U = N3.frac (2030509169696891875861) (455325664616049445000) := by simp only [q11EdgeS005G031082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2030509169696891875861 : Int) * (2030509169696891875861 : Int) * (207321460858047141582429878684808025000000 : Int) = (4122967488223161248960398825659063434491321 : Int) * 455325664616049445000 * 455325664616049445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F04U * q11EdgeS005G031082F04U) = N3.frac (4122967488223161248960398825659063434491321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04U ^ 2) = (q11EdgeS005G031082F04U * q11EdgeS005G031082F04U) := pow_two q11EdgeS005G031082F04U
  have hBridge8 : (q11EdgeS005G031082F04U ^ 2) = N3.frac (4122967488223161248960398825659063434491321) (207321460858047141582429878684808025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42254340473125000 : Int) * (42254340473125000 : Int) * (8292858434321885663297195147392321 : Int) = (1785429288818769448847265625000000 : Int) * 91065132923209889 * 91065132923209889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G031082Y * q11EdgeS005G031082Y) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G031082Y ^ 2) = (q11EdgeS005G031082Y * q11EdgeS005G031082Y) := pow_two q11EdgeS005G031082Y
  have hBridge16 : (q11EdgeS005G031082Y ^ 2) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := hBridge15.trans hBridge14
  have hInt17 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((4122967488223161248960398825659063434491321 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 207321460858047141582429878684808025000000) * (207321460858047141582429878684808025000000 : Int) = (4167603220443630485181580466284063434491321 : Int) * 207321460858047141582429878684808025000000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082F04U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (4167603220443630485181580466284063434491321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082F04LogArgument = N3.frac (4167603220443630485181580466284063434491321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4167603220443630485181580466284063434491321 : Int) * 207321460858047141582429878684808025000000 = (4167603220443630485181580466284063434491321 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082F04U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082F04AtanArgument_exact : q11EdgeS005G031082F04U / q11EdgeS005G031082Y = q11EdgeS005G031082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G031082F04U = N3.frac (2030509169696891875861) (455325664616049445000) := by simp only [q11EdgeS005G031082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2030509169696891875861 : Int) * 91065132923209889 * (211271702365625000000 : Int) = (2030509169696891875861 : Int) * 455325664616049445000 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F04U / q11EdgeS005G031082Y) = N3.frac (2030509169696891875861) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082F04AtanArgument = N3.frac (2030509169696891875861) (211271702365625000000) := by simp only [q11EdgeS005G031082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2030509169696891875861 : Int) * 211271702365625000000 = (2030509169696891875861 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082F04U / q11EdgeS005G031082Y) = q11EdgeS005G031082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082F04LogK : Int := 4
def q11EdgeS005G031082F04LogDown : Rat := ((1381407941883 : Rat) / 1099511627776)
def q11EdgeS005G031082F04LogUp : Rat := ((345351985471 : Rat) / 274877906944)
def q11EdgeS005G031082F04LogY : Rat := ((281896314107 : Rat) / 2480919569659)
theorem q11EdgeS005G031082F04LogK_exact : logRed q11EdgeS005G031082F04LogArgument = q11EdgeS005G031082F04LogK := by
  have hBridge1 : q11EdgeS005G031082F04LogArgument = N3.frac (4167603220443630485181580466284063434491321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207321460858047141582429878684808025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (82734816692691685093037131691670656443081 : Int) * 4167603220443630485181580466284063434491321 + (-1663146145431435356525446798958174325915937 : Int) * 207321460858047141582429878684808025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082F04LogArgument.num = (4167603220443630485181580466284063434491321 : Int) ∧ q11EdgeS005G031082F04LogArgument.den = (207321460858047141582429878684808025000000 : Nat) := N3.canonical hInt2 (82734816692691685093037131691670656443081) (-1663146145431435356525446798958174325915937) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4167603220443630485181580466284063434491321 := by decide +kernel
  have hInt6 : (4167603220443630485181580466284063434491321 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4167603220443630485181580466284063434491321 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 207321460858047141582429878684808025000000 := by decide +kernel
  have hInt9 : (207321460858047141582429878684808025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 207321460858047141582429878684808025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3317143373728754265318878058956928400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4167603220443630485181580466284063434491321 : Int) * 1 * (3317143373728754265318878058956928400000000 : Int) = (4167603220443630485181580466284063434491321 : Int) * 207321460858047141582429878684808025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082F04LogArgument / pow2z (4 : Int)) = N3.frac (4167603220443630485181580466284063434491321) (3317143373728754265318878058956928400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3317143373728754265318878058956928400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (4167603220443630485181580466284063434491321 : Int) * 3 ≤ (4 : Int) * 3317143373728754265318878058956928400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G031082F04LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3317143373728754265318878058956928400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3317143373728754265318878058956928400000000 ≤ (4167603220443630485181580466284063434491321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G031082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 137 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4167603220443630485181580466284063434491321 : Int) - (Nat.log2 207321460858047141582429878684808025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G031082F04LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G031082F04LogDown_exact : rdn (q11EdgeS005G031082F04LogArgument / pow2z q11EdgeS005G031082F04LogK) = q11EdgeS005G031082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G031082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G031082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F04LogArgument = N3.frac (4167603220443630485181580466284063434491321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3317143373728754265318878058956928400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4167603220443630485181580466284063434491321 : Int) * 1 * (3317143373728754265318878058956928400000000 : Int) = (4167603220443630485181580466284063434491321 : Int) * 207321460858047141582429878684808025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F04LogArgument / pow2z q11EdgeS005G031082F04LogK) = N3.frac (4167603220443630485181580466284063434491321) (3317143373728754265318878058956928400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3317143373728754265318878058956928400000000 : Nat) := by decide +kernel
  have hInt17 : (1381407941883 : Int) * 3317143373728754265318878058956928400000000 ≤ (4167603220443630485181580466284063434491321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4167603220443630485181580466284063434491321 : Int) * 1099511627776 < ((1381407941883 : Int)+1) * 3317143373728754265318878058956928400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G031082F04LogArgument / pow2z q11EdgeS005G031082F04LogK)) = N3.frac (1381407941883) 1099511627776 := root129_rdn_cert (1381407941883 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082F04LogDown = N3.frac (1381407941883) (1099511627776) := by simp only [q11EdgeS005G031082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1381407941883 : Int) * 1099511627776 = (1381407941883 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G031082F04LogArgument / pow2z q11EdgeS005G031082F04LogK)) = q11EdgeS005G031082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082F04LogUp_exact : rup (q11EdgeS005G031082F04LogArgument / pow2z q11EdgeS005G031082F04LogK) = q11EdgeS005G031082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G031082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G031082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F04LogArgument = N3.frac (4167603220443630485181580466284063434491321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3317143373728754265318878058956928400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4167603220443630485181580466284063434491321 : Int) * 1 * (3317143373728754265318878058956928400000000 : Int) = (4167603220443630485181580466284063434491321 : Int) * 207321460858047141582429878684808025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F04LogArgument / pow2z q11EdgeS005G031082F04LogK) = N3.frac (4167603220443630485181580466284063434491321) (3317143373728754265318878058956928400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3317143373728754265318878058956928400000000 : Nat) := by decide +kernel
  have hInt17 : ((1381407941884 : Int)-1) * 3317143373728754265318878058956928400000000 < (4167603220443630485181580466284063434491321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4167603220443630485181580466284063434491321 : Int) * 1099511627776 ≤ (1381407941884 : Int) * 3317143373728754265318878058956928400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G031082F04LogArgument / pow2z q11EdgeS005G031082F04LogK)) = N3.frac (1381407941884) 1099511627776 := root129_rup_cert (1381407941884 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082F04LogUp = N3.frac (345351985471) (274877906944) := by simp only [q11EdgeS005G031082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1381407941884 : Int) * 274877906944 = (345351985471 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G031082F04LogArgument / pow2z q11EdgeS005G031082F04LogK)) = q11EdgeS005G031082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082F04LogY_exact : logCoordinate q11EdgeS005G031082F04LogDown = q11EdgeS005G031082F04LogY := by
  have hBridge1 : q11EdgeS005G031082F04LogDown = N3.frac (1381407941883) (1099511627776) := by simp only [q11EdgeS005G031082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1381407941883 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (281896314107 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082F04LogDown - (1 : Rat)) = N3.frac (281896314107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1381407941883 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2480919569659 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082F04LogDown + (1 : Rat)) = N3.frac (2480919569659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (281896314107 : Int) * 1099511627776 * (2480919569659 : Int) = (281896314107 : Int) * 1099511627776 * (2480919569659 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082F04LogDown - (1 : Rat)) / (q11EdgeS005G031082F04LogDown + (1 : Rat))) = N3.frac (281896314107) (2480919569659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082F04LogDown = ((q11EdgeS005G031082F04LogDown - (1 : Rat)) / (q11EdgeS005G031082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082F04LogDown = N3.frac (281896314107) (2480919569659) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (281896314107 : Int) * 2480919569659 = (281896314107 : Int) * 2480919569659 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082F04LogDown = q11EdgeS005G031082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082F04LogH0 : Rat := ((30740410212642371890824552765837568038531516909298835970037987885493815416306471598332979618279149165431926505046144889823566348 : Rat) / 30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465)
def q11EdgeS005G031082F04LogH1 : Rat := ((1670574519641301912844022361804340779141660981846805001608436042625929495895701756725318860265579387267 : Rat) / 4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265)
def q11EdgeS005G031082F04LogH2 : Rat := ((163093376814982599767041302203875170142144415649300271429491653539045169685088 : Rat) / 807940442998460238850692300254266802717463447333919999251693317593156684282065)
def q11EdgeS005G031082F04LogH3 : Rat := ((3788531150965149748362772162373067187827747674246015 : Rat) / 26253304396219596709227649663971027796989397959935973)
def q11EdgeS005G031082F04LogH4 : Rat := ((68419770809450986952006132 : Rat) / 609341229200582777584251819)
def q11EdgeS005G031082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082F04LogP1 : Rat := ((79465531907112407207449 : Rat) / 6154961911116997753376281)
def q11EdgeS005G031082F04LogP2 : Rat := ((6314770761280300053709243190530772482521087601 : Rat) / 37883556127301005352420850885961079072134773390961)
def q11EdgeS005G031082F04LogP3 : Rat := ((501806617416620189835521792802919841716383869732468553727482708739849 : Rat) / 233171845021200646132955930809312208576468527369096680880719572176957196041)
def q11EdgeS005G031082F04LogP4 : Rat := ((39876329767520580288018285110113552904029450250706343215972555959006972622915923651915935201 : Rat) / 1435163824850365546455016043948994431375719107326824062830116368271160212656018346003295126556503521)
def q11EdgeS005G031082F04LogP5 : Rat := ((3168793755479442952029154705027963678231762549714403740918496710577469587909775668251363284278036318501447648512249 : Rat) / 8833378678166986156091728034742337142775275922945166543266528323808139149678478321320697328834785060747816064009396014385401)
def q11EdgeS005G031082F04LogP6 : Rat := ((251809881283110225244094337131002523148187400951702659029865617997877221042913525539194618658880790122954505727188392452461972609560542801 : Rat) / 54369109310590812548476366777454160972654703034556899844717224581576462244122243192002674318371445141866274322348515151247003710413078134692906073681)
theorem q11EdgeS005G031082F04LogH6_exact : hsum (q11EdgeS005G031082F04LogY ^ 2) 6 0 = q11EdgeS005G031082F04LogH6 := by
  have hBridge1 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge8 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082F04LogH5_exact : hsum (q11EdgeS005G031082F04LogY ^ 2) 5 1 = q11EdgeS005G031082F04LogH5 := by
  have hBridge1 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge8 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (79465531907112407207449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6154961911116997753376281 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH6)) = q11EdgeS005G031082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F04LogY ^ 2) 5 0 q11EdgeS005G031082F04LogH6 q11EdgeS005G031082F04LogH5 q11EdgeS005G031082F04LogH6_exact hBridge32
theorem q11EdgeS005G031082F04LogH4_exact : hsum (q11EdgeS005G031082F04LogY ^ 2) 4 2 = q11EdgeS005G031082F04LogH4 := by
  have hBridge1 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge8 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F04LogH4 = N3.frac (68419770809450986952006132) (609341229200582777584251819) := by simp only [q11EdgeS005G031082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67704581022286975287139091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (79465531907112407207449 : Int) * (1 : Int) * (67704581022286975287139091 : Int) = (79465531907112407207449 : Int) * 6154961911116997753376281 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH5) = N3.frac (79465531907112407207449) (67704581022286975287139091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67704581022286975287139091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (609341229200582777584251819 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67704581022286975287139091 + (79465531907112407207449 : Int) * 9) * (609341229200582777584251819 : Int) = (68419770809450986952006132 : Int) * 9 * 67704581022286975287139091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH5)) = N3.frac (68419770809450986952006132) (609341229200582777584251819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (609341229200582777584251819 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (609341229200582777584251819 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68419770809450986952006132 : Int) * 609341229200582777584251819 = (68419770809450986952006132 : Int) * 609341229200582777584251819 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH5)) = q11EdgeS005G031082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F04LogY ^ 2) 4 1 q11EdgeS005G031082F04LogH5 q11EdgeS005G031082F04LogH4 q11EdgeS005G031082F04LogH5_exact hBridge32
theorem q11EdgeS005G031082F04LogH3_exact : hsum (q11EdgeS005G031082F04LogY ^ 2) 3 3 = q11EdgeS005G031082F04LogH3 := by
  have hBridge1 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge8 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F04LogH3 = N3.frac (3788531150965149748362772162373067187827747674246015) (26253304396219596709227649663971027796989397959935973) := by simp only [q11EdgeS005G031082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F04LogH4 = N3.frac (68419770809450986952006132) (609341229200582777584251819) := by simp only [q11EdgeS005G031082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (609341229200582777584251819 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3750472056602799529889664237710146828141342565705139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (79465531907112407207449 : Int) * (68419770809450986952006132 : Int) * (3750472056602799529889664237710146828141342565705139 : Int) = (5437013480335745496158274951845765669486444077268 : Int) * 6154961911116997753376281 * 609341229200582777584251819 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH4) = N3.frac (5437013480335745496158274951845765669486444077268) (3750472056602799529889664237710146828141342565705139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3750472056602799529889664237710146828141342565705139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26253304396219596709227649663971027796989397959935973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3750472056602799529889664237710146828141342565705139 + (5437013480335745496158274951845765669486444077268 : Int) * 7) * (26253304396219596709227649663971027796989397959935973 : Int) = (3788531150965149748362772162373067187827747674246015 : Int) * 7 * 3750472056602799529889664237710146828141342565705139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH4)) = N3.frac (3788531150965149748362772162373067187827747674246015) (26253304396219596709227649663971027796989397959935973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26253304396219596709227649663971027796989397959935973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26253304396219596709227649663971027796989397959935973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3788531150965149748362772162373067187827747674246015 : Int) * 26253304396219596709227649663971027796989397959935973 = (3788531150965149748362772162373067187827747674246015 : Int) * 26253304396219596709227649663971027796989397959935973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH4)) = q11EdgeS005G031082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F04LogY ^ 2) 3 2 q11EdgeS005G031082F04LogH4 q11EdgeS005G031082F04LogH3 q11EdgeS005G031082F04LogH4_exact hBridge32
theorem q11EdgeS005G031082F04LogH2_exact : hsum (q11EdgeS005G031082F04LogY ^ 2) 2 4 = q11EdgeS005G031082F04LogH2 := by
  have hBridge1 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge8 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F04LogH2 = N3.frac (163093376814982599767041302203875170142144415649300271429491653539045169685088) (807940442998460238850692300254266802717463447333919999251693317593156684282065) := by simp only [q11EdgeS005G031082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F04LogH3 = N3.frac (3788531150965149748362772162373067187827747674246015) (26253304396219596709227649663971027796989397959935973) := by simp only [q11EdgeS005G031082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26253304396219596709227649663971027796989397959935973 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (161588088599692047770138460050853360543492689466783999850338663518631336856413 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (79465531907112407207449 : Int) * (3788531150965149748362772162373067187827747674246015 : Int) * (161588088599692047770138460050853360543492689466783999850338663518631336856413 : Int) = (301057643058110399380568430604361919730345236503254315830598004082766565735 : Int) * 6154961911116997753376281 * 26253304396219596709227649663971027796989397959935973 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH3) = N3.frac (301057643058110399380568430604361919730345236503254315830598004082766565735) (161588088599692047770138460050853360543492689466783999850338663518631336856413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (161588088599692047770138460050853360543492689466783999850338663518631336856413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (807940442998460238850692300254266802717463447333919999251693317593156684282065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 161588088599692047770138460050853360543492689466783999850338663518631336856413 + (301057643058110399380568430604361919730345236503254315830598004082766565735 : Int) * 5) * (807940442998460238850692300254266802717463447333919999251693317593156684282065 : Int) = (163093376814982599767041302203875170142144415649300271429491653539045169685088 : Int) * 5 * 161588088599692047770138460050853360543492689466783999850338663518631336856413 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH3)) = N3.frac (163093376814982599767041302203875170142144415649300271429491653539045169685088) (807940442998460238850692300254266802717463447333919999251693317593156684282065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (807940442998460238850692300254266802717463447333919999251693317593156684282065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (807940442998460238850692300254266802717463447333919999251693317593156684282065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (163093376814982599767041302203875170142144415649300271429491653539045169685088 : Int) * 807940442998460238850692300254266802717463447333919999251693317593156684282065 = (163093376814982599767041302203875170142144415649300271429491653539045169685088 : Int) * 807940442998460238850692300254266802717463447333919999251693317593156684282065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH3)) = q11EdgeS005G031082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F04LogY ^ 2) 2 3 q11EdgeS005G031082F04LogH3 q11EdgeS005G031082F04LogH2 q11EdgeS005G031082F04LogH3_exact hBridge32
theorem q11EdgeS005G031082F04LogH1_exact : hsum (q11EdgeS005G031082F04LogY ^ 2) 1 5 = q11EdgeS005G031082F04LogH1 := by
  have hBridge1 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge8 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F04LogH1 = N3.frac (1670574519641301912844022361804340779141660981846805001608436042625929495895701756725318860265579387267) (4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265) := by simp only [q11EdgeS005G031082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F04LogH2 = N3.frac (163093376814982599767041302203875170142144415649300271429491653539045169685088) (807940442998460238850692300254266802717463447333919999251693317593156684282065) := by simp only [q11EdgeS005G031082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (807940442998460238850692300254266802717463447333919999251693317593156684282065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (79465531907112407207449 : Int) * (163093376814982599767041302203875170142144415649300271429491653539045169685088 : Int) * (4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 : Int) = (12960301939129706688478831043252210902705412884323209039651637272739450278000567091512989092817820512 : Int) * 6154961911116997753376281 * 807940442998460238850692300254266802717463447333919999251693317593156684282065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH2) = N3.frac (12960301939129706688478831043252210902705412884323209039651637272739450278000567091512989092817820512) (4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 + (12960301939129706688478831043252210902705412884323209039651637272739450278000567091512989092817820512 : Int) * 3) * (4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 : Int) = (1670574519641301912844022361804340779141660981846805001608436042625929495895701756725318860265579387267 : Int) * 3 * 4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH2)) = N3.frac (1670574519641301912844022361804340779141660981846805001608436042625929495895701756725318860265579387267) (4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1670574519641301912844022361804340779141660981846805001608436042625929495895701756725318860265579387267 : Int) * 4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 = (1670574519641301912844022361804340779141660981846805001608436042625929495895701756725318860265579387267 : Int) * 4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH2)) = q11EdgeS005G031082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F04LogY ^ 2) 1 4 q11EdgeS005G031082F04LogH2 q11EdgeS005G031082F04LogH1 q11EdgeS005G031082F04LogH2_exact hBridge32
theorem q11EdgeS005G031082F04LogH0_exact : hsum (q11EdgeS005G031082F04LogY ^ 2) 0 6 = q11EdgeS005G031082F04LogH0 := by
  have hBridge1 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge8 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F04LogH0 = N3.frac (30740410212642371890824552765837568038531516909298835970037987885493815416306471598332979618279149165431926505046144889823566348) (30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465) := by simp only [q11EdgeS005G031082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F04LogH1 = N3.frac (1670574519641301912844022361804340779141660981846805001608436042625929495895701756725318860265579387267) (4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265) := by simp only [q11EdgeS005G031082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (79465531907112407207449 : Int) * (1670574519641301912844022361804340779141660981846805001608436042625929495895701756725318860265579387267 : Int) * (30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 : Int) = (132753092793764859966715125455369838815185836293833897619467243498613262670544214956763373866618929940743843253587699978151883 : Int) * 6154961911116997753376281 * 4972842653106516618466630592283265704716866706887445377706353216059570136853103568901417613518284700265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH1) = N3.frac (132753092793764859966715125455369838815185836293833897619467243498613262670544214956763373866618929940743843253587699978151883) (30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 + (132753092793764859966715125455369838815185836293833897619467243498613262670544214956763373866618929940743843253587699978151883 : Int) * 1) * (30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 : Int) = (30740410212642371890824552765837568038531516909298835970037987885493815416306471598332979618279149165431926505046144889823566348 : Int) * 1 * 30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH1)) = N3.frac (30740410212642371890824552765837568038531516909298835970037987885493815416306471598332979618279149165431926505046144889823566348) (30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30740410212642371890824552765837568038531516909298835970037987885493815416306471598332979618279149165431926505046144889823566348 : Int) * 30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 = (30740410212642371890824552765837568038531516909298835970037987885493815416306471598332979618279149165431926505046144889823566348 : Int) * 30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082F04LogY ^ 2) * q11EdgeS005G031082F04LogH1)) = q11EdgeS005G031082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F04LogY ^ 2) 0 5 q11EdgeS005G031082F04LogH1 q11EdgeS005G031082F04LogH0 q11EdgeS005G031082F04LogH1_exact hBridge32
theorem q11EdgeS005G031082F04LogP0_exact : (q11EdgeS005G031082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082F04LogP0 := by
  have hBridge1 : q11EdgeS005G031082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082F04LogP1_exact : (q11EdgeS005G031082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082F04LogP1 := by
  have hBridge1 : q11EdgeS005G031082F04LogP1 = N3.frac (79465531907112407207449) (6154961911116997753376281) := by simp only [q11EdgeS005G031082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge10 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (79465531907112407207449 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 1 * 6154961911116997753376281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F04LogP0 * (q11EdgeS005G031082F04LogY ^ 2)) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (79465531907112407207449 : Int) * 6154961911116997753376281 = (79465531907112407207449 : Int) * 6154961911116997753376281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F04LogP0 * (q11EdgeS005G031082F04LogY ^ 2)) = q11EdgeS005G031082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F04LogY ^ 2) 0 q11EdgeS005G031082F04LogP0 q11EdgeS005G031082F04LogP1 q11EdgeS005G031082F04LogP0_exact hBridge19
theorem q11EdgeS005G031082F04LogP2_exact : (q11EdgeS005G031082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082F04LogP2 := by
  have hBridge1 : q11EdgeS005G031082F04LogP2 = N3.frac (6314770761280300053709243190530772482521087601) (37883556127301005352420850885961079072134773390961) := by simp only [q11EdgeS005G031082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F04LogP1 = N3.frac (79465531907112407207449) (6154961911116997753376281) := by simp only [q11EdgeS005G031082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge10 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge9.trans hBridge8
  have hInt11 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37883556127301005352420850885961079072134773390961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (79465531907112407207449 : Int) * (79465531907112407207449 : Int) * (37883556127301005352420850885961079072134773390961 : Int) = (6314770761280300053709243190530772482521087601 : Int) * 6154961911116997753376281 * 6154961911116997753376281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F04LogP1 * (q11EdgeS005G031082F04LogY ^ 2)) = N3.frac (6314770761280300053709243190530772482521087601) (37883556127301005352420850885961079072134773390961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37883556127301005352420850885961079072134773390961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37883556127301005352420850885961079072134773390961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6314770761280300053709243190530772482521087601 : Int) * 37883556127301005352420850885961079072134773390961 = (6314770761280300053709243190530772482521087601 : Int) * 37883556127301005352420850885961079072134773390961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F04LogP1 * (q11EdgeS005G031082F04LogY ^ 2)) = q11EdgeS005G031082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F04LogY ^ 2) 1 q11EdgeS005G031082F04LogP1 q11EdgeS005G031082F04LogP2 q11EdgeS005G031082F04LogP1_exact hBridge19
theorem q11EdgeS005G031082F04LogP3_exact : (q11EdgeS005G031082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082F04LogP3 := by
  have hBridge1 : q11EdgeS005G031082F04LogP3 = N3.frac (501806617416620189835521792802919841716383869732468553727482708739849) (233171845021200646132955930809312208576468527369096680880719572176957196041) := by simp only [q11EdgeS005G031082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F04LogP2 = N3.frac (6314770761280300053709243190530772482521087601) (37883556127301005352420850885961079072134773390961) := by simp only [q11EdgeS005G031082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge10 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge9.trans hBridge8
  have hInt11 : (37883556127301005352420850885961079072134773390961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (233171845021200646132955930809312208576468527369096680880719572176957196041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6314770761280300053709243190530772482521087601 : Int) * (79465531907112407207449 : Int) * (233171845021200646132955930809312208576468527369096680880719572176957196041 : Int) = (501806617416620189835521792802919841716383869732468553727482708739849 : Int) * 37883556127301005352420850885961079072134773390961 * 6154961911116997753376281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F04LogP2 * (q11EdgeS005G031082F04LogY ^ 2)) = N3.frac (501806617416620189835521792802919841716383869732468553727482708739849) (233171845021200646132955930809312208576468527369096680880719572176957196041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (233171845021200646132955930809312208576468527369096680880719572176957196041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (233171845021200646132955930809312208576468527369096680880719572176957196041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (501806617416620189835521792802919841716383869732468553727482708739849 : Int) * 233171845021200646132955930809312208576468527369096680880719572176957196041 = (501806617416620189835521792802919841716383869732468553727482708739849 : Int) * 233171845021200646132955930809312208576468527369096680880719572176957196041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F04LogP2 * (q11EdgeS005G031082F04LogY ^ 2)) = q11EdgeS005G031082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F04LogY ^ 2) 2 q11EdgeS005G031082F04LogP2 q11EdgeS005G031082F04LogP3 q11EdgeS005G031082F04LogP2_exact hBridge19
theorem q11EdgeS005G031082F04LogP4_exact : (q11EdgeS005G031082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082F04LogP4 := by
  have hBridge1 : q11EdgeS005G031082F04LogP4 = N3.frac (39876329767520580288018285110113552904029450250706343215972555959006972622915923651915935201) (1435163824850365546455016043948994431375719107326824062830116368271160212656018346003295126556503521) := by simp only [q11EdgeS005G031082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F04LogP3 = N3.frac (501806617416620189835521792802919841716383869732468553727482708739849) (233171845021200646132955930809312208576468527369096680880719572176957196041) := by simp only [q11EdgeS005G031082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge10 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge9.trans hBridge8
  have hInt11 : (233171845021200646132955930809312208576468527369096680880719572176957196041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1435163824850365546455016043948994431375719107326824062830116368271160212656018346003295126556503521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (501806617416620189835521792802919841716383869732468553727482708739849 : Int) * (79465531907112407207449 : Int) * (1435163824850365546455016043948994431375719107326824062830116368271160212656018346003295126556503521 : Int) = (39876329767520580288018285110113552904029450250706343215972555959006972622915923651915935201 : Int) * 233171845021200646132955930809312208576468527369096680880719572176957196041 * 6154961911116997753376281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F04LogP3 * (q11EdgeS005G031082F04LogY ^ 2)) = N3.frac (39876329767520580288018285110113552904029450250706343215972555959006972622915923651915935201) (1435163824850365546455016043948994431375719107326824062830116368271160212656018346003295126556503521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1435163824850365546455016043948994431375719107326824062830116368271160212656018346003295126556503521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1435163824850365546455016043948994431375719107326824062830116368271160212656018346003295126556503521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39876329767520580288018285110113552904029450250706343215972555959006972622915923651915935201 : Int) * 1435163824850365546455016043948994431375719107326824062830116368271160212656018346003295126556503521 = (39876329767520580288018285110113552904029450250706343215972555959006972622915923651915935201 : Int) * 1435163824850365546455016043948994431375719107326824062830116368271160212656018346003295126556503521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F04LogP3 * (q11EdgeS005G031082F04LogY ^ 2)) = q11EdgeS005G031082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F04LogY ^ 2) 3 q11EdgeS005G031082F04LogP3 q11EdgeS005G031082F04LogP4 q11EdgeS005G031082F04LogP3_exact hBridge19
theorem q11EdgeS005G031082F04LogP5_exact : (q11EdgeS005G031082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082F04LogP5 := by
  have hBridge1 : q11EdgeS005G031082F04LogP5 = N3.frac (3168793755479442952029154705027963678231762549714403740918496710577469587909775668251363284278036318501447648512249) (8833378678166986156091728034742337142775275922945166543266528323808139149678478321320697328834785060747816064009396014385401) := by simp only [q11EdgeS005G031082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F04LogP4 = N3.frac (39876329767520580288018285110113552904029450250706343215972555959006972622915923651915935201) (1435163824850365546455016043948994431375719107326824062830116368271160212656018346003295126556503521) := by simp only [q11EdgeS005G031082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge10 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge9.trans hBridge8
  have hInt11 : (1435163824850365546455016043948994431375719107326824062830116368271160212656018346003295126556503521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8833378678166986156091728034742337142775275922945166543266528323808139149678478321320697328834785060747816064009396014385401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39876329767520580288018285110113552904029450250706343215972555959006972622915923651915935201 : Int) * (79465531907112407207449 : Int) * (8833378678166986156091728034742337142775275922945166543266528323808139149678478321320697328834785060747816064009396014385401 : Int) = (3168793755479442952029154705027963678231762549714403740918496710577469587909775668251363284278036318501447648512249 : Int) * 1435163824850365546455016043948994431375719107326824062830116368271160212656018346003295126556503521 * 6154961911116997753376281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F04LogP4 * (q11EdgeS005G031082F04LogY ^ 2)) = N3.frac (3168793755479442952029154705027963678231762549714403740918496710577469587909775668251363284278036318501447648512249) (8833378678166986156091728034742337142775275922945166543266528323808139149678478321320697328834785060747816064009396014385401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8833378678166986156091728034742337142775275922945166543266528323808139149678478321320697328834785060747816064009396014385401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8833378678166986156091728034742337142775275922945166543266528323808139149678478321320697328834785060747816064009396014385401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3168793755479442952029154705027963678231762549714403740918496710577469587909775668251363284278036318501447648512249 : Int) * 8833378678166986156091728034742337142775275922945166543266528323808139149678478321320697328834785060747816064009396014385401 = (3168793755479442952029154705027963678231762549714403740918496710577469587909775668251363284278036318501447648512249 : Int) * 8833378678166986156091728034742337142775275922945166543266528323808139149678478321320697328834785060747816064009396014385401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F04LogP4 * (q11EdgeS005G031082F04LogY ^ 2)) = q11EdgeS005G031082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F04LogY ^ 2) 4 q11EdgeS005G031082F04LogP4 q11EdgeS005G031082F04LogP5 q11EdgeS005G031082F04LogP4_exact hBridge19
theorem q11EdgeS005G031082F04LogP6_exact : (q11EdgeS005G031082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082F04LogP6 := by
  have hBridge1 : q11EdgeS005G031082F04LogP6 = N3.frac (251809881283110225244094337131002523148187400951702659029865617997877221042913525539194618658880790122954505727188392452461972609560542801) (54369109310590812548476366777454160972654703034556899844717224581576462244122243192002674318371445141866274322348515151247003710413078134692906073681) := by simp only [q11EdgeS005G031082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F04LogP5 = N3.frac (3168793755479442952029154705027963678231762549714403740918496710577469587909775668251363284278036318501447648512249) (8833378678166986156091728034742337142775275922945166543266528323808139149678478321320697328834785060747816064009396014385401) := by simp only [q11EdgeS005G031082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge10 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge9.trans hBridge8
  have hInt11 : (8833378678166986156091728034742337142775275922945166543266528323808139149678478321320697328834785060747816064009396014385401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (54369109310590812548476366777454160972654703034556899844717224581576462244122243192002674318371445141866274322348515151247003710413078134692906073681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3168793755479442952029154705027963678231762549714403740918496710577469587909775668251363284278036318501447648512249 : Int) * (79465531907112407207449 : Int) * (54369109310590812548476366777454160972654703034556899844717224581576462244122243192002674318371445141866274322348515151247003710413078134692906073681 : Int) = (251809881283110225244094337131002523148187400951702659029865617997877221042913525539194618658880790122954505727188392452461972609560542801 : Int) * 8833378678166986156091728034742337142775275922945166543266528323808139149678478321320697328834785060747816064009396014385401 * 6154961911116997753376281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F04LogP5 * (q11EdgeS005G031082F04LogY ^ 2)) = N3.frac (251809881283110225244094337131002523148187400951702659029865617997877221042913525539194618658880790122954505727188392452461972609560542801) (54369109310590812548476366777454160972654703034556899844717224581576462244122243192002674318371445141866274322348515151247003710413078134692906073681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54369109310590812548476366777454160972654703034556899844717224581576462244122243192002674318371445141866274322348515151247003710413078134692906073681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (54369109310590812548476366777454160972654703034556899844717224581576462244122243192002674318371445141866274322348515151247003710413078134692906073681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (251809881283110225244094337131002523148187400951702659029865617997877221042913525539194618658880790122954505727188392452461972609560542801 : Int) * 54369109310590812548476366777454160972654703034556899844717224581576462244122243192002674318371445141866274322348515151247003710413078134692906073681 = (251809881283110225244094337131002523148187400951702659029865617997877221042913525539194618658880790122954505727188392452461972609560542801 : Int) * 54369109310590812548476366777454160972654703034556899844717224581576462244122243192002674318371445141866274322348515151247003710413078134692906073681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F04LogP5 * (q11EdgeS005G031082F04LogY ^ 2)) = q11EdgeS005G031082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F04LogY ^ 2) 5 q11EdgeS005G031082F04LogP5 q11EdgeS005G031082F04LogP6 q11EdgeS005G031082F04LogP5_exact hBridge19
def q11EdgeS005G031082F04LogPositive : QI := ⟨((103107590839 : Rat) / 34359738368), ((824860726713 : Rat) / 274877906944)⟩
theorem q11EdgeS005G031082F04LogPositive_exact : logPos q11EdgeS005G031082F04LogArgument q11EdgeS005G031082F04LogK = q11EdgeS005G031082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082F04LogArgument q11EdgeS005G031082F04LogK q11EdgeS005G031082F04LogDown q11EdgeS005G031082F04LogUp q11EdgeS005G031082F04LogY q11EdgeS005G031082F04LogH0 q11EdgeS005G031082F04LogP6 q11EdgeS005G031082F04LogPositive
    q11EdgeS005G031082F04LogDown_exact q11EdgeS005G031082F04LogUp_exact q11EdgeS005G031082F04LogY_exact q11EdgeS005G031082F04LogH0_exact q11EdgeS005G031082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F04LogDown = N3.frac (1381407941883) (1099511627776) := by simp only [q11EdgeS005G031082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082F04LogUp = N3.frac (345351985471) (274877906944) := by simp only [q11EdgeS005G031082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082F04LogY = N3.frac (281896314107) (2480919569659) := by simp only [q11EdgeS005G031082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082F04LogH0 = N3.frac (30740410212642371890824552765837568038531516909298835970037987885493815416306471598332979618279149165431926505046144889823566348) (30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465) := by simp only [q11EdgeS005G031082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082F04LogP6 = N3.frac (251809881283110225244094337131002523148187400951702659029865617997877221042913525539194618658880790122954505727188392452461972609560542801) (54369109310590812548476366777454160972654703034556899844717224581576462244122243192002674318371445141866274322348515151247003710413078134692906073681) := by simp only [q11EdgeS005G031082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1381407941883 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2480919569659 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2480919569659 ≤ (281896314107 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G031082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (281896314107 : Int) * (30740410212642371890824552765837568038531516909298835970037987885493815416306471598332979618279149165431926505046144889823566348 : Int) * (75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435 : Int) = (8665608333081064728993385637706342698730864369682886493739298673691425339401008087460547960051647991947305260392626780391136967046762871236 : Int) * 2480919569659 * 30607657119848607030857837640382198199716331073005002072418520641995202153635927383376216244412530235491182661792557189845414465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogH0) = N3.frac (8665608333081064728993385637706342698730864369682886493739298673691425339401008087460547960051647991947305260392626780391136967046762871236) (75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (8665608333081064728993385637706342698730864369682886493739298673691425339401008087460547960051647991947305260392626780391136967046762871236 : Int) * (75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435 : Int) = (17331216666162129457986771275412685397461728739365772987478597347382850678802016174921095920103295983894610520785253560782273934093525742472 : Int) * 1 * 75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogH0)) = N3.frac (17331216666162129457986771275412685397461728739365772987478597347382850678802016174921095920103295983894610520785253560782273934093525742472) (75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (54369109310590812548476366777454160972654703034556899844717224581576462244122243192002674318371445141866274322348515151247003710413078134692906073681 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (134885387273574088838805124941653421663877418719295345368505020733469533050491416982093017280311216839072803495926520055249357742451190063047866974436773866044779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (281896314107 : Int) * (251809881283110225244094337131002523148187400951702659029865617997877221042913525539194618658880790122954505727188392452461972609560542801 : Int) * (134885387273574088838805124941653421663877418719295345368505020733469533050491416982093017280311216839072803495926520055249357742451190063047866974436773866044779 : Int) = (70984277389430020249312738006621040473190974086381123506350118145129269562333421321835572761267942297568726497342429528743608296217509244664113593707 : Int) * 2480919569659 * 54369109310590812548476366777454160972654703034556899844717224581576462244122243192002674318371445141866274322348515151247003710413078134692906073681 := by decide +kernel
  have hBridge31 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogP6) = N3.frac (70984277389430020249312738006621040473190974086381123506350118145129269562333421321835572761267942297568726497342429528743608296217509244664113593707) (134885387273574088838805124941653421663877418719295345368505020733469533050491416982093017280311216839072803495926520055249357742451190063047866974436773866044779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2480919569659 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (281896314107 : Int) * (281896314107 : Int) * (6154961911116997753376281 : Int) = (79465531907112407207449 : Int) * 2480919569659 * 2480919569659 := by decide +kernel
  have hBridge36 : (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) = N3.frac (79465531907112407207449) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G031082F04LogY ^ 2) = (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogY) := pow_two q11EdgeS005G031082F04LogY
  have hBridge38 : (q11EdgeS005G031082F04LogY ^ 2) = N3.frac (79465531907112407207449) (6154961911116997753376281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6154961911116997753376281 - (79465531907112407207449 : Int) * 1) * (6154961911116997753376281 : Int) = (6075496379209885346168832 : Int) * 1 * 6154961911116997753376281 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G031082F04LogY ^ 2)) = N3.frac (6075496379209885346168832) (6154961911116997753376281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (134885387273574088838805124941653421663877418719295345368505020733469533050491416982093017280311216839072803495926520055249357742451190063047866974436773866044779 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6154961911116997753376281 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (133143907927157436998508191847297056601423115113527243013375243678369096035695322343183420996939786722384981892267580162124987257847825220603826493868740588863488 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6075496379209885346168832 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (70984277389430020249312738006621040473190974086381123506350118145129269562333421321835572761267942297568726497342429528743608296217509244664113593707 : Int) * 6154961911116997753376281 * (133143907927157436998508191847297056601423115113527243013375243678369096035695322343183420996939786722384981892267580162124987257847825220603826493868740588863488 : Int) = (70984277389430020249312738006621040473190974086381123506350118145129269562333421321835572761267942297568726497342429528743608296217509244664113593707 : Int) * 134885387273574088838805124941653421663877418719295345368505020733469533050491416982093017280311216839072803495926520055249357742451190063047866974436773866044779 * (6075496379209885346168832 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogP6) / ((1 : Rat) - (q11EdgeS005G031082F04LogY ^ 2))) = N3.frac (70984277389430020249312738006621040473190974086381123506350118145129269562333421321835572761267942297568726497342429528743608296217509244664113593707) (133143907927157436998508191847297056601423115113527243013375243678369096035695322343183420996939786722384981892267580162124987257847825220603826493868740588863488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (133143907927157436998508191847297056601423115113527243013375243678369096035695322343183420996939786722384981892267580162124987257847825220603826493868740588863488 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (66571953963578718499254095923648528300711557556763621506687621839184548017847661171591710498469893361192490946133790081062493628923912610301913246934370294431744 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (70984277389430020249312738006621040473190974086381123506350118145129269562333421321835572761267942297568726497342429528743608296217509244664113593707 : Int) * (66571953963578718499254095923648528300711557556763621506687621839184548017847661171591710498469893361192490946133790081062493628923912610301913246934370294431744 : Int) = (70984277389430020249312738006621040473190974086381123506350118145129269562333421321835572761267942297568726497342429528743608296217509244664113593707 : Int) * 1 * 133143907927157436998508191847297056601423115113527243013375243678369096035695322343183420996939786722384981892267580162124987257847825220603826493868740588863488 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogP6) / ((1 : Rat) - (q11EdgeS005G031082F04LogY ^ 2)))) = N3.frac (70984277389430020249312738006621040473190974086381123506350118145129269562333421321835572761267942297568726497342429528743608296217509244664113593707) (66571953963578718499254095923648528300711557556763621506687621839184548017847661171591710498469893361192490946133790081062493628923912610301913246934370294431744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G031082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G031082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G031082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G031082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((345351985471 : Int) * 1099511627776 - (1381407941883 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G031082F04LogUp - q11EdgeS005G031082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1381407941883 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1381407941883 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1381407941883 : Int) = (1 : Int) * 1099511627776 * (1381407941883 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G031082F04LogUp - q11EdgeS005G031082F04LogDown) / q11EdgeS005G031082F04LogDown) = N3.frac (1) (1381407941883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (66571953963578718499254095923648528300711557556763621506687621839184548017847661171591710498469893361192490946133790081062493628923912610301913246934370294431744 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((17331216666162129457986771275412685397461728739365772987478597347382850678802016174921095920103295983894610520785253560782273934093525742472 : Int) * 66571953963578718499254095923648528300711557556763621506687621839184548017847661171591710498469893361192490946133790081062493628923912610301913246934370294431744 - (70984277389430020249312738006621040473190974086381123506350118145129269562333421321835572761267942297568726497342429528743608296217509244664113593707 : Int) * 75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435) * (76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320 : Int) = (17549290683679686119353930079818512530295450045337275341797966168113918227314285641184269289952223378602618132704495232457687779347473769122854814913666407710107199 : Int) * 75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435 * 66571953963578718499254095923648528300711557556763621506687621839184548017847661171591710498469893361192490946133790081062493628923912610301913246934370294431744 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogP6) / ((1 : Rat) - (q11EdgeS005G031082F04LogY ^ 2))))) = N3.frac (17549290683679686119353930079818512530295450045337275341797966168113918227314285641184269289952223378602618132704495232457687779347473769122854814913666407710107199) (76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G031082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (7332859690469114290870521620923428553325829408460806163809223482538047119199185242956965029309532817094547943380787615168302549496375948419447879811210412032000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((17549290683679686119353930079818512530295450045337275341797966168113918227314285641184269289952223378602618132704495232457687779347473769122854814913666407710107199 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320) * (7332859690469114290870521620923428553325829408460806163809223482538047119199185242956965029309532817094547943380787615168302549496375948419447879811210412032000000000000000000000 : Int) = (22004634859178638980744550028299165003565064764301972825220012970407032707804249115925739532864042660785181272967006700666775781204870073246344942452641736489625904624724392180751 : Int) * 76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogP6) / ((1 : Rat) - (q11EdgeS005G031082F04LogY ^ 2))))) + ((q11EdgeS005G031082F04LogK : Rat) * L2.lo)) = N3.frac (22004634859178638980744550028299165003565064764301972825220012970407032707804249115925739532864042660785181272967006700666775781204870073246344942452641736489625904624724392180751) (7332859690469114290870521620923428553325829408460806163809223482538047119199185242956965029309532817094547943380787615168302549496375948419447879811210412032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (66571953963578718499254095923648528300711557556763621506687621839184548017847661171591710498469893361192490946133790081062493628923912610301913246934370294431744 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((17331216666162129457986771275412685397461728739365772987478597347382850678802016174921095920103295983894610520785253560782273934093525742472 : Int) * 66571953963578718499254095923648528300711557556763621506687621839184548017847661171591710498469893361192490946133790081062493628923912610301913246934370294431744 + (70984277389430020249312738006621040473190974086381123506350118145129269562333421321835572761267942297568726497342429528743608296217509244664113593707 : Int) * 75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435) * (76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320 : Int) = (17549290683843659800123513426594424955090744648830346491937506563413587000229534253873259493205663551681147079411878990666548791558871504287117261268840510111570369 : Int) * 75935135530045033542226428292384295157924684621513939453458959384480145330141154966127096315583659675102110817783353124960432019242293717435 * 66571953963578718499254095923648528300711557556763621506687621839184548017847661171591710498469893361192490946133790081062493628923912610301913246934370294431744 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogP6) / ((1 : Rat) - (q11EdgeS005G031082F04LogY ^ 2))))) = N3.frac (17549290683843659800123513426594424955090744648830346491937506563413587000229534253873259493205663551681147079411878990666548791558871504287117261268840510111570369) (76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1381407941883 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((17549290683843659800123513426594424955090744648830346491937506563413587000229534253873259493205663551681147079411878990666548791558871504287117261268840510111570369 : Int) * 1381407941883 + (1 : Int) * 76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320) * (76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320 : Int) = (17549290683899320843104867418184156888026028646452498628586981380772218312380494810955590524014100264889445560641798146109398466973898611583830117881774413472553409 : Int) * 76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320 * 1381407941883 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogP6) / ((1 : Rat) - (q11EdgeS005G031082F04LogY ^ 2))))) + ((q11EdgeS005G031082F04LogUp - q11EdgeS005G031082F04LogDown) / q11EdgeS005G031082F04LogDown)) = N3.frac (17549290683899320843104867418184156888026028646452498628586981380772218312380494810955590524014100264889445560641798146109398466973898611583830117881774413472553409) (76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G031082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (7332859690469114290870521620923428553325829408460806163809223482538047119199185242956965029309532817094547943380787615168302549496375948419447879811210412032000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((17549290683899320843104867418184156888026028646452498628586981380772218312380494810955590524014100264889445560641798146109398466973898611583830117881774413472553409 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320) * (7332859690469114290870521620923428553325829408460806163809223482538047119199185242956965029309532817094547943380787615168302549496375948419447879811210412032000000000000000000000 : Int) = (22004634859199584980277106539765894934175448038788751035625200825991229563008555335281165734293822961011352874304461860901267129070696007907779499750704679187345578658922847110129 : Int) * 76890606827933419866638480791814050187321848978061982840224203224258152960614048653188425625732726832177327042784527543627180141407119064898709800209197690068664320 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogP6) / ((1 : Rat) - (q11EdgeS005G031082F04LogY ^ 2))))) + ((q11EdgeS005G031082F04LogUp - q11EdgeS005G031082F04LogDown) / q11EdgeS005G031082F04LogDown)) + ((q11EdgeS005G031082F04LogK : Rat) * L2.hi)) = N3.frac (22004634859199584980277106539765894934175448038788751035625200825991229563008555335281165734293822961011352874304461860901267129070696007907779499750704679187345578658922847110129) (7332859690469114290870521620923428553325829408460806163809223482538047119199185242956965029309532817094547943380787615168302549496375948419447879811210412032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7332859690469114290870521620923428553325829408460806163809223482538047119199185242956965029309532817094547943380787615168302549496375948419447879811210412032000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3299442906848 : Int) * 7332859690469114290870521620923428553325829408460806163809223482538047119199185242956965029309532817094547943380787615168302549496375948419447879811210412032000000000000000000000 ≤ (22004634859178638980744550028299165003565064764301972825220012970407032707804249115925739532864042660785181272967006700666775781204870073246344942452641736489625904624724392180751 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (22004634859178638980744550028299165003565064764301972825220012970407032707804249115925739532864042660785181272967006700666775781204870073246344942452641736489625904624724392180751 : Int) * 1099511627776 < ((3299442906848 : Int)+1) * 7332859690469114290870521620923428553325829408460806163809223482538047119199185242956965029309532817094547943380787615168302549496375948419447879811210412032000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogP6) / ((1 : Rat) - (q11EdgeS005G031082F04LogY ^ 2))))) + ((q11EdgeS005G031082F04LogK : Rat) * L2.lo))) = N3.frac (3299442906848) 1099511627776 := root129_rdn_cert (3299442906848 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7332859690469114290870521620923428553325829408460806163809223482538047119199185242956965029309532817094547943380787615168302549496375948419447879811210412032000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3299442906852 : Int)-1) * 7332859690469114290870521620923428553325829408460806163809223482538047119199185242956965029309532817094547943380787615168302549496375948419447879811210412032000000000000000000000 < (22004634859199584980277106539765894934175448038788751035625200825991229563008555335281165734293822961011352874304461860901267129070696007907779499750704679187345578658922847110129 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (22004634859199584980277106539765894934175448038788751035625200825991229563008555335281165734293822961011352874304461860901267129070696007907779499750704679187345578658922847110129 : Int) * 1099511627776 ≤ (3299442906852 : Int) * 7332859690469114290870521620923428553325829408460806163809223482538047119199185242956965029309532817094547943380787615168302549496375948419447879811210412032000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogP6) / ((1 : Rat) - (q11EdgeS005G031082F04LogY ^ 2))))) + ((q11EdgeS005G031082F04LogUp - q11EdgeS005G031082F04LogDown) / q11EdgeS005G031082F04LogDown)) + ((q11EdgeS005G031082F04LogK : Rat) * L2.hi))) = N3.frac (3299442906852) 1099511627776 := root129_rup_cert (3299442906852 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G031082F04LogPositive.lo = N3.frac (103107590839) (34359738368) := by simp only [q11EdgeS005G031082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G031082F04LogPositive.hi = N3.frac (824860726713) (274877906944) := by simp only [q11EdgeS005G031082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3299442906848 : Int) * 34359738368 = (103107590839 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogP6) / ((1 : Rat) - (q11EdgeS005G031082F04LogY ^ 2))))) + ((q11EdgeS005G031082F04LogK : Rat) * L2.lo))) = q11EdgeS005G031082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3299442906852 : Int) * 274877906944 = (824860726713 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082F04LogY * q11EdgeS005G031082F04LogP6) / ((1 : Rat) - (q11EdgeS005G031082F04LogY ^ 2))))) + ((q11EdgeS005G031082F04LogUp - q11EdgeS005G031082F04LogDown) / q11EdgeS005G031082F04LogDown)) + ((q11EdgeS005G031082F04LogK : Rat) * L2.hi))) = q11EdgeS005G031082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G031082F04LogValue : QI := ⟨((103107590839 : Rat) / 34359738368), ((824860726713 : Rat) / 274877906944)⟩
theorem q11EdgeS005G031082F04LogValue_exact : logI q11EdgeS005G031082F04LogArgument = q11EdgeS005G031082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082F04LogArgument q11EdgeS005G031082F04LogK q11EdgeS005G031082F04LogPositive q11EdgeS005G031082F04LogValue q11EdgeS005G031082F04LogK_exact q11EdgeS005G031082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F04LogArgument = N3.frac (4167603220443630485181580466284063434491321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 207321460858047141582429878684808025000000 < (4167603220443630485181580466284063434491321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082F04LogPositive.lo = N3.frac (103107590839) (34359738368) := by simp only [q11EdgeS005G031082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082F04LogPositive.hi = N3.frac (824860726713) (274877906944) := by simp only [q11EdgeS005G031082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082F04LogValue.lo = N3.frac (103107590839) (34359738368) := by simp only [q11EdgeS005G031082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082F04LogValue.hi = N3.frac (824860726713) (274877906944) := by simp only [q11EdgeS005G031082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (103107590839 : Int) * 34359738368 = (103107590839 : Int) * 34359738368 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082F04LogPositive.lo = q11EdgeS005G031082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (824860726713 : Int) * 274877906944 = (824860726713 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082F04LogPositive.hi = q11EdgeS005G031082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082F04AtanMagnitude : Rat := ((2030509169696891875861 : Rat) / 211271702365625000000)
def q11EdgeS005G031082F04AtanReduced : Rat := ((211271702365625000000 : Rat) / 2030509169696891875861)
def q11EdgeS005G031082F04AtanRatio : Rat := ((211271702365625000000 : Rat) / 2030509169696891875861)
def q11EdgeS005G031082F04AtanDown : Rat := ((114402681277 : Rat) / 1099511627776)
def q11EdgeS005G031082F04AtanUp : Rat := ((57201340639 : Rat) / 549755813888)
def q11EdgeS005G031082F04AtanIndex : Nat := 0
theorem q11EdgeS005G031082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082F04AtanArgument = q11EdgeS005G031082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082F04AtanArgument = N3.frac (2030509169696891875861) (211271702365625000000) := by simp only [q11EdgeS005G031082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 211271702365625000000 ≤ (2030509169696891875861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G031082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G031082F04AtanMagnitude = N3.frac (2030509169696891875861) (211271702365625000000) := by simp only [q11EdgeS005G031082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2030509169696891875861 : Int) * 211271702365625000000 = (2030509169696891875861 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082F04AtanArgument = q11EdgeS005G031082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G031082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082F04AtanMagnitude = q11EdgeS005G031082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G031082F04AtanMagnitude = N3.frac (2030509169696891875861) (211271702365625000000) := by simp only [q11EdgeS005G031082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 211271702365625000000 < (2030509169696891875861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G031082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2030509169696891875861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2030509169696891875861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 211271702365625000000 * (2030509169696891875861 : Int) = (211271702365625000000 : Int) * 1 * (2030509169696891875861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G031082F04AtanMagnitude) = N3.frac (211271702365625000000) (2030509169696891875861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G031082F04AtanReduced = N3.frac (211271702365625000000) (2030509169696891875861) := by simp only [q11EdgeS005G031082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2030509169696891875861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2030509169696891875861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (211271702365625000000 : Int) * 2030509169696891875861 = (211271702365625000000 : Int) * 2030509169696891875861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G031082F04AtanMagnitude) = q11EdgeS005G031082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G031082F04AtanIndex_exact : atIdx q11EdgeS005G031082F04AtanReduced = q11EdgeS005G031082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G031082F04AtanReduced = N3.frac (211271702365625000000) (2030509169696891875861) := by simp only [q11EdgeS005G031082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2030509169696891875861 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (211271702365625000000 : Int) * 8 < (1 : Int) * 2030509169696891875861 := by decide +kernel
  have hBridge13 : q11EdgeS005G031082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G031082F04AtanIndex]
theorem q11EdgeS005G031082F04AtanRatio_exact : (q11EdgeS005G031082F04AtanReduced - (q11EdgeS005G031082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082F04AtanReduced * ((q11EdgeS005G031082F04AtanIndex : Rat) / 4)) = q11EdgeS005G031082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G031082F04AtanReduced = N3.frac (211271702365625000000) (2030509169696891875861) := by simp only [q11EdgeS005G031082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G031082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G031082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G031082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2030509169696891875861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2030509169696891875861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((211271702365625000000 : Int) * 1 - (0 : Int) * 2030509169696891875861) * (2030509169696891875861 : Int) = (211271702365625000000 : Int) * 2030509169696891875861 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082F04AtanReduced - ((q11EdgeS005G031082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (211271702365625000000) (2030509169696891875861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2030509169696891875861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (211271702365625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2030509169696891875861 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082F04AtanReduced * ((q11EdgeS005G031082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082F04AtanReduced * ((q11EdgeS005G031082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2030509169696891875861 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2030509169696891875861 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (211271702365625000000 : Int) * 1 * (2030509169696891875861 : Int) = (211271702365625000000 : Int) * 2030509169696891875861 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082F04AtanReduced - ((q11EdgeS005G031082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082F04AtanReduced * ((q11EdgeS005G031082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (211271702365625000000) (2030509169696891875861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082F04AtanRatio = N3.frac (211271702365625000000) (2030509169696891875861) := by simp only [q11EdgeS005G031082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2030509169696891875861 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2030509169696891875861 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (211271702365625000000 : Int) * 2030509169696891875861 = (211271702365625000000 : Int) * 2030509169696891875861 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082F04AtanReduced - ((q11EdgeS005G031082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082F04AtanReduced * ((q11EdgeS005G031082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082F04AtanDown_exact : rdn q11EdgeS005G031082F04AtanRatio = q11EdgeS005G031082F04AtanDown := by
  have hBridge1 : q11EdgeS005G031082F04AtanRatio = N3.frac (211271702365625000000) (2030509169696891875861) := by simp only [q11EdgeS005G031082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2030509169696891875861 : Nat) := by decide +kernel
  have hInt3 : (114402681277 : Int) * 2030509169696891875861 ≤ (211271702365625000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (211271702365625000000 : Int) * 1099511627776 < ((114402681277 : Int)+1) * 2030509169696891875861 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082F04AtanRatio) = N3.frac (114402681277) 1099511627776 := root129_rdn_cert (114402681277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (114402681277 : Int) * 1099511627776 = (114402681277 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082F04AtanRatio) = q11EdgeS005G031082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082F04AtanUp_exact : rup q11EdgeS005G031082F04AtanRatio = q11EdgeS005G031082F04AtanUp := by
  have hBridge1 : q11EdgeS005G031082F04AtanRatio = N3.frac (211271702365625000000) (2030509169696891875861) := by simp only [q11EdgeS005G031082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2030509169696891875861 : Nat) := by decide +kernel
  have hInt3 : ((114402681278 : Int)-1) * 2030509169696891875861 < (211271702365625000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (211271702365625000000 : Int) * 1099511627776 ≤ (114402681278 : Int) * 2030509169696891875861 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082F04AtanRatio) = N3.frac (114402681278) 1099511627776 := root129_rup_cert (114402681278 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082F04AtanUp = N3.frac (57201340639) (549755813888) := by simp only [q11EdgeS005G031082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (114402681278 : Int) * 549755813888 = (57201340639 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082F04AtanRatio) = q11EdgeS005G031082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082F04AtanH0 : Rat := ((8915415075511549029223294237944547584980095096684427458499889859036331903414132826417437812802629492281206809618095659091853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G031082F04AtanH1 : Rat := ((2451162672384674318266131521327553053165099050789332558767449857681430325356809851537587766381202203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G031082F04AtanH2 : Rat := ((1215035629785367552866555189213976989133257015494587115413012810800146348413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G031082F04AtanH3 : Rat := ((143481129725476689223800316218244624133015271157999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G031082F04AtanH4 : Rat := ((13180392254410619304611375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G031082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082F04AtanP1 : Rat := ((13087973483366846350729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G031082F04AtanP2 : Rat := ((171295049901313701910487515683257184478831441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G031082F04AtanP3 : Rat := ((2241905070940394461423265927993924718069901127805109456881158470489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G031082F04AtanP4 : Rat := ((29341994120693551278623094477290762568338611867651359956642279781858130205923836890136481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G031082F04AtanP5 : Rat := ((384027241000743104170008007739271560292080237499706715841455620025774452605138179980565932440193719149603844649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G031082F04AtanP6 : Rat := ((5026138347108255122613820342931223898888641244498387253696814214932871180976752179996760887631084296069028652632821938082513883899121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G031082F04AtanH6_exact : hsum (-q11EdgeS005G031082F04AtanDown ^ 2) 6 0 = q11EdgeS005G031082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge8 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (-13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082F04AtanH5_exact : hsum (-q11EdgeS005G031082F04AtanDown ^ 2) 5 1 = q11EdgeS005G031082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge8 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (-13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-13087973483366846350729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH6)) = q11EdgeS005G031082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F04AtanDown ^ 2) 5 0 q11EdgeS005G031082F04AtanH6 q11EdgeS005G031082F04AtanH5 q11EdgeS005G031082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cda13d114732dcce : q11EdgeS005G031082F04AtanH4 = N3.frac (13180392254410619304611375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanH4_exact : hsum (-q11EdgeS005G031082F04AtanDown ^ 2) 4 2 = q11EdgeS005G031082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge8 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (-13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F04AtanH4 = N3.frac (13180392254410619304611375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cda13d114732dcce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13087973483366846350729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13087973483366846350729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH5) = N3.frac (-13087973483366846350729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13087973483366846350729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13180392254410619304611375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH5)) = N3.frac (13180392254410619304611375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13180392254410619304611375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13180392254410619304611375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH5)) = q11EdgeS005G031082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F04AtanDown ^ 2) 4 1 q11EdgeS005G031082F04AtanH5 q11EdgeS005G031082F04AtanH4 q11EdgeS005G031082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b422be2f39824a61 : q11EdgeS005G031082F04AtanH3 = N3.frac (143481129725476689223800316218244624133015271157999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanH3_exact : hsum (-q11EdgeS005G031082F04AtanDown ^ 2) 3 3 = q11EdgeS005G031082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge8 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (-13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F04AtanH3 = N3.frac (143481129725476689223800316218244624133015271157999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b422be2f39824a61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F04AtanH4 = N3.frac (13180392254410619304611375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cda13d114732dcce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13087973483366846350729 : Int) * (13180392254410619304611375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-172504624326099954052068888666770687560292942375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH4) = N3.frac (-172504624326099954052068888666770687560292942375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-172504624326099954052068888666770687560292942375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143481129725476689223800316218244624133015271157999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH4)) = N3.frac (143481129725476689223800316218244624133015271157999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143481129725476689223800316218244624133015271157999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143481129725476689223800316218244624133015271157999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH4)) = q11EdgeS005G031082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F04AtanDown ^ 2) 3 2 q11EdgeS005G031082F04AtanH4 q11EdgeS005G031082F04AtanH3 q11EdgeS005G031082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_02dffd28f303f9af : q11EdgeS005G031082F04AtanH2 = N3.frac (1215035629785367552866555189213976989133257015494587115413012810800146348413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanH2_exact : hsum (-q11EdgeS005G031082F04AtanDown ^ 2) 2 4 = q11EdgeS005G031082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge8 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (-13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F04AtanH2 = N3.frac (1215035629785367552866555189213976989133257015494587115413012810800146348413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02dffd28f303f9af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F04AtanH3 = N3.frac (143481129725476689223800316218244624133015271157999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b422be2f39824a61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13087973483366846350729 : Int) * (143481129725476689223800316218244624133015271157999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1877877221210557506933995760173108467037865008043364513052057339127831271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH3) = N3.frac (-1877877221210557506933995760173108467037865008043364513052057339127831271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1877877221210557506933995760173108467037865008043364513052057339127831271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215035629785367552866555189213976989133257015494587115413012810800146348413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH3)) = N3.frac (1215035629785367552866555189213976989133257015494587115413012810800146348413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215035629785367552866555189213976989133257015494587115413012810800146348413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215035629785367552866555189213976989133257015494587115413012810800146348413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH3)) = q11EdgeS005G031082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F04AtanDown ^ 2) 2 3 q11EdgeS005G031082F04AtanH3 q11EdgeS005G031082F04AtanH2 q11EdgeS005G031082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_894ace160a5fceef : q11EdgeS005G031082F04AtanH1 = N3.frac (2451162672384674318266131521327553053165099050789332558767449857681430325356809851537587766381202203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanH1_exact : hsum (-q11EdgeS005G031082F04AtanDown ^ 2) 1 5 = q11EdgeS005G031082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge8 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (-13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F04AtanH1 = N3.frac (2451162672384674318266131521327553053165099050789332558767449857681430325356809851537587766381202203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_894ace160a5fceef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F04AtanH2 = N3.frac (1215035629785367552866555189213976989133257015494587115413012810800146348413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02dffd28f303f9af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13087973483366846350729 : Int) * (1215035629785367552866555189213976989133257015494587115413012810800146348413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15902354103976826900118549298279639201024672532601390521383199353233457919829983738933444030543077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH2) = N3.frac (-15902354103976826900118549298279639201024672532601390521383199353233457919829983738933444030543077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15902354103976826900118549298279639201024672532601390521383199353233457919829983738933444030543077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451162672384674318266131521327553053165099050789332558767449857681430325356809851537587766381202203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH2)) = N3.frac (2451162672384674318266131521327553053165099050789332558767449857681430325356809851537587766381202203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451162672384674318266131521327553053165099050789332558767449857681430325356809851537587766381202203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451162672384674318266131521327553053165099050789332558767449857681430325356809851537587766381202203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH2)) = q11EdgeS005G031082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F04AtanDown ^ 2) 1 4 q11EdgeS005G031082F04AtanH2 q11EdgeS005G031082F04AtanH1 q11EdgeS005G031082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_58c5f2b741c58cdf : q11EdgeS005G031082F04AtanH0 = N3.frac (8915415075511549029223294237944547584980095096684427458499889859036331903414132826417437812802629492281206809618095659091853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanH0_exact : hsum (-q11EdgeS005G031082F04AtanDown ^ 2) 0 6 = q11EdgeS005G031082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge8 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (-13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F04AtanH0 = N3.frac (8915415075511549029223294237944547584980095096684427458499889859036331903414132826417437812802629492281206809618095659091853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58c5f2b741c58cdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F04AtanH1 = N3.frac (2451162672384674318266131521327553053165099050789332558767449857681430325356809851537587766381202203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_894ace160a5fceef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13087973483366846350729 : Int) * (2451162672384674318266131521327553053165099050789332558767449857681430325356809851537587766381202203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-32080752059589233934465693045888559572335475468832013458344811377012106874221912974283336313048093644197681267474405455987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH1) = N3.frac (-32080752059589233934465693045888559572335475468832013458344811377012106874221912974283336313048093644197681267474405455987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-32080752059589233934465693045888559572335475468832013458344811377012106874221912974283336313048093644197681267474405455987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915415075511549029223294237944547584980095096684427458499889859036331903414132826417437812802629492281206809618095659091853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH1)) = N3.frac (8915415075511549029223294237944547584980095096684427458499889859036331903414132826417437812802629492281206809618095659091853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915415075511549029223294237944547584980095096684427458499889859036331903414132826417437812802629492281206809618095659091853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915415075511549029223294237944547584980095096684427458499889859036331903414132826417437812802629492281206809618095659091853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082F04AtanDown ^ 2)) * q11EdgeS005G031082F04AtanH1)) = q11EdgeS005G031082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F04AtanDown ^ 2) 0 5 q11EdgeS005G031082F04AtanH1 q11EdgeS005G031082F04AtanH0 q11EdgeS005G031082F04AtanH1_exact hBridge33
theorem q11EdgeS005G031082F04AtanP0_exact : (q11EdgeS005G031082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G031082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa97011cc0e9f500 : q11EdgeS005G031082F04AtanP1 = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanP1_exact : (q11EdgeS005G031082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G031082F04AtanP1 = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa97011cc0e9f500
  have hBridge2 : q11EdgeS005G031082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge10 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13087973483366846350729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F04AtanP0 * (q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13087973483366846350729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13087973483366846350729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F04AtanP0 * (q11EdgeS005G031082F04AtanDown ^ 2)) = q11EdgeS005G031082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F04AtanDown ^ 2) 0 q11EdgeS005G031082F04AtanP0 q11EdgeS005G031082F04AtanP1 q11EdgeS005G031082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c4f0c265ea2aca2b : q11EdgeS005G031082F04AtanP2 = N3.frac (171295049901313701910487515683257184478831441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanP2_exact : (q11EdgeS005G031082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G031082F04AtanP2 = N3.frac (171295049901313701910487515683257184478831441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4f0c265ea2aca2b
  have hBridge2 : q11EdgeS005G031082F04AtanP1 = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa97011cc0e9f500
  have hBridge3 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge10 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13087973483366846350729 : Int) * (13087973483366846350729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (171295049901313701910487515683257184478831441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F04AtanP1 * (q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (171295049901313701910487515683257184478831441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171295049901313701910487515683257184478831441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (171295049901313701910487515683257184478831441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F04AtanP1 * (q11EdgeS005G031082F04AtanDown ^ 2)) = q11EdgeS005G031082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F04AtanDown ^ 2) 1 q11EdgeS005G031082F04AtanP1 q11EdgeS005G031082F04AtanP2 q11EdgeS005G031082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ebebce62d522befc : q11EdgeS005G031082F04AtanP3 = N3.frac (2241905070940394461423265927993924718069901127805109456881158470489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanP3_exact : (q11EdgeS005G031082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G031082F04AtanP3 = N3.frac (2241905070940394461423265927993924718069901127805109456881158470489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebebce62d522befc
  have hBridge2 : q11EdgeS005G031082F04AtanP2 = N3.frac (171295049901313701910487515683257184478831441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4f0c265ea2aca2b
  have hBridge3 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge10 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (171295049901313701910487515683257184478831441 : Int) * (13087973483366846350729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2241905070940394461423265927993924718069901127805109456881158470489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F04AtanP2 * (q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (2241905070940394461423265927993924718069901127805109456881158470489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2241905070940394461423265927993924718069901127805109456881158470489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2241905070940394461423265927993924718069901127805109456881158470489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F04AtanP2 * (q11EdgeS005G031082F04AtanDown ^ 2)) = q11EdgeS005G031082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F04AtanDown ^ 2) 2 q11EdgeS005G031082F04AtanP2 q11EdgeS005G031082F04AtanP3 q11EdgeS005G031082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_edc3488e64ad08b9 : q11EdgeS005G031082F04AtanP4 = N3.frac (29341994120693551278623094477290762568338611867651359956642279781858130205923836890136481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanP4_exact : (q11EdgeS005G031082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G031082F04AtanP4 = N3.frac (29341994120693551278623094477290762568338611867651359956642279781858130205923836890136481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edc3488e64ad08b9
  have hBridge2 : q11EdgeS005G031082F04AtanP3 = N3.frac (2241905070940394461423265927993924718069901127805109456881158470489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebebce62d522befc
  have hBridge3 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge10 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2241905070940394461423265927993924718069901127805109456881158470489 : Int) * (13087973483366846350729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (29341994120693551278623094477290762568338611867651359956642279781858130205923836890136481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F04AtanP3 * (q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (29341994120693551278623094477290762568338611867651359956642279781858130205923836890136481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29341994120693551278623094477290762568338611867651359956642279781858130205923836890136481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (29341994120693551278623094477290762568338611867651359956642279781858130205923836890136481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F04AtanP3 * (q11EdgeS005G031082F04AtanDown ^ 2)) = q11EdgeS005G031082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F04AtanDown ^ 2) 3 q11EdgeS005G031082F04AtanP3 q11EdgeS005G031082F04AtanP4 q11EdgeS005G031082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_711bc065a7b9a14d : q11EdgeS005G031082F04AtanP5 = N3.frac (384027241000743104170008007739271560292080237499706715841455620025774452605138179980565932440193719149603844649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanP5_exact : (q11EdgeS005G031082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G031082F04AtanP5 = N3.frac (384027241000743104170008007739271560292080237499706715841455620025774452605138179980565932440193719149603844649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_711bc065a7b9a14d
  have hBridge2 : q11EdgeS005G031082F04AtanP4 = N3.frac (29341994120693551278623094477290762568338611867651359956642279781858130205923836890136481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edc3488e64ad08b9
  have hBridge3 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge10 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29341994120693551278623094477290762568338611867651359956642279781858130205923836890136481 : Int) * (13087973483366846350729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (384027241000743104170008007739271560292080237499706715841455620025774452605138179980565932440193719149603844649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F04AtanP4 * (q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (384027241000743104170008007739271560292080237499706715841455620025774452605138179980565932440193719149603844649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384027241000743104170008007739271560292080237499706715841455620025774452605138179980565932440193719149603844649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (384027241000743104170008007739271560292080237499706715841455620025774452605138179980565932440193719149603844649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F04AtanP4 * (q11EdgeS005G031082F04AtanDown ^ 2)) = q11EdgeS005G031082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F04AtanDown ^ 2) 4 q11EdgeS005G031082F04AtanP4 q11EdgeS005G031082F04AtanP5 q11EdgeS005G031082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0355591e525babba : q11EdgeS005G031082F04AtanP6 = N3.frac (5026138347108255122613820342931223898888641244498387253696814214932871180976752179996760887631084296069028652632821938082513883899121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanP6_exact : (q11EdgeS005G031082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G031082F04AtanP6 = N3.frac (5026138347108255122613820342931223898888641244498387253696814214932871180976752179996760887631084296069028652632821938082513883899121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0355591e525babba
  have hBridge2 : q11EdgeS005G031082F04AtanP5 = N3.frac (384027241000743104170008007739271560292080237499706715841455620025774452605138179980565932440193719149603844649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_711bc065a7b9a14d
  have hBridge3 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114402681277 : Int) * (114402681277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13087973483366846350729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F04AtanDown ^ 2) = (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanDown) := pow_two q11EdgeS005G031082F04AtanDown
  have hBridge10 : (q11EdgeS005G031082F04AtanDown ^ 2) = N3.frac (13087973483366846350729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384027241000743104170008007739271560292080237499706715841455620025774452605138179980565932440193719149603844649 : Int) * (13087973483366846350729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5026138347108255122613820342931223898888641244498387253696814214932871180976752179996760887631084296069028652632821938082513883899121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F04AtanP5 * (q11EdgeS005G031082F04AtanDown ^ 2)) = N3.frac (5026138347108255122613820342931223898888641244498387253696814214932871180976752179996760887631084296069028652632821938082513883899121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5026138347108255122613820342931223898888641244498387253696814214932871180976752179996760887631084296069028652632821938082513883899121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5026138347108255122613820342931223898888641244498387253696814214932871180976752179996760887631084296069028652632821938082513883899121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F04AtanP5 * (q11EdgeS005G031082F04AtanDown ^ 2)) = q11EdgeS005G031082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F04AtanDown ^ 2) 5 q11EdgeS005G031082F04AtanP5 q11EdgeS005G031082F04AtanP6 q11EdgeS005G031082F04AtanP5_exact hBridge19
def q11EdgeS005G031082F04AtanSeries : QI := ⟨((16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523 : Rat) / (45045 * 2 ^ 520)), ((16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G031082F04AtanShifted : QI := ⟨((16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523 : Rat) / (45045 * 2 ^ 520)), ((16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G031082F04AtanPositive : QI := ⟨((4326535583218804140895499595205330551244141407747971082944694758462381029346290455599516112885075110790622427337962121507142239469759766157402430053805783252691944731341311807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4326535583221562242165916956395564157858259927312353961224053638151045357230578177930483940741472502801716265276546840454707047498501278736984231385158003637710741514043437249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G031082F04AtanValue : QI := ⟨((1613116329395 : Rat) / 1099511627776), ((1613116329397 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_00557765cc278b1d : q11EdgeS005G031082F04AtanSeries.lo = N3.frac (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_092db37a3b27fc7d : q11EdgeS005G031082F04AtanSeries.hi = N3.frac (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanSeries_exact : atser q11EdgeS005G031082F04AtanRatio = q11EdgeS005G031082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082F04AtanRatio q11EdgeS005G031082F04AtanDown q11EdgeS005G031082F04AtanUp q11EdgeS005G031082F04AtanH0 q11EdgeS005G031082F04AtanP6 q11EdgeS005G031082F04AtanSeries
    q11EdgeS005G031082F04AtanDown_exact q11EdgeS005G031082F04AtanUp_exact q11EdgeS005G031082F04AtanH0_exact q11EdgeS005G031082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F04AtanDown = N3.frac (114402681277) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082F04AtanUp = N3.frac (57201340639) (549755813888) := by simp only [q11EdgeS005G031082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082F04AtanH0 = N3.frac (8915415075511549029223294237944547584980095096684427458499889859036331903414132826417437812802629492281206809618095659091853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58c5f2b741c58cdf
  have hBridge7 : q11EdgeS005G031082F04AtanP6 = N3.frac (5026138347108255122613820342931223898888641244498387253696814214932871180976752179996760887631084296069028652632821938082513883899121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0355591e525babba
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (114402681277 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G031082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (114402681277 : Int) * (8915415075511549029223294237944547584980095096684427458499889859036331903414132826417437812802629492281206809618095659091853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1019947389335908631322791289567560676964437891735139053983990044082937937109473785877977303853027211912967234297661015778782506026336281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanH0) = N3.frac (1019947389335908631322791289567560676964437891735139053983990044082937937109473785877977303853027211912967234297661015778782506026336281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (114402681277 : Int) * (5026138347108255122613820342931223898888641244498387253696814214932871180976752179996760887631084296069028652632821938082513883899121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (575003703378333305407991443847699647636082498809945626725195976621248235667781965194784370720038548281104988938133475091547264386638521783457517 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanP6) = N3.frac (575003703378333305407991443847699647636082498809945626725195976621248235667781965194784370720038548281104988938133475091547264386638521783457517) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (575003703378333305407991443847699647636082498809945626725195976621248235667781965194784370720038548281104988938133475091547264386638521783457517 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (575003703378333305407991443847699647636082498809945626725195976621248235667781965194784370720038548281104988938133475091547264386638521783457517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanP6) / (13 : Rat)) = N3.frac (575003703378333305407991443847699647636082498809945626725195976621248235667781965194784370720038548281104988938133475091547264386638521783457517) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1019947389335908631322791289567560676964437891735139053983990044082937937109473785877977303853027211912967234297661015778782506026336281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (575003703378333305407991443847699647636082498809945626725195976621248235667781965194784370720038548281104988938133475091547264386638521783457517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanH0) - ((q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanP6) / (13 : Rat))) = N3.frac (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1019947389335908631322791289567560676964437891735139053983990044082937937109473785877977303853027211912967234297661015778782506026336281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (575003703378333305407991443847699647636082498809945626725195976621248235667781965194784370720038548281104988938133475091547264386638521783457517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16029529537019282582802402472162062071447495208235566306810236231767728814026659292346169180566225637693056280717805183056982292258574134758298382445886946725333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanH0) + ((q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanP6) / (13 : Rat))) = N3.frac (16029529537019282582802402472162062071447495208235566306810236231767728814026659292346169180566225637693056280717805183056982292258574134758298382445886946725333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((57201340639 : Int) * 1099511627776 - (114402681277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082F04AtanUp - q11EdgeS005G031082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16029529537019282582802402472162062071447495208235566306810236231767728814026659292346169180566225637693056280717805183056982292258574134758298382445886946725333 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanH0) + ((q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G031082F04AtanUp - q11EdgeS005G031082F04AtanDown)) = N3.frac (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G031082F04AtanSeries.lo = N3.frac (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00557765cc278b1d
  have hBridge52 : q11EdgeS005G031082F04AtanSeries.hi = N3.frac (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_092db37a3b27fc7d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanH0) - ((q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanP6) / (13 : Rat))) = q11EdgeS005G031082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanH0) + ((q11EdgeS005G031082F04AtanDown * q11EdgeS005G031082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G031082F04AtanUp - q11EdgeS005G031082F04AtanDown)) = q11EdgeS005G031082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0c3ee101e43806a3 : q11EdgeS005G031082F04AtanShifted.lo = N3.frac (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1046c44d2aeb5de5 : q11EdgeS005G031082F04AtanShifted.hi = N3.frac (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanShifted_exact : atanS q11EdgeS005G031082F04AtanReduced = q11EdgeS005G031082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082F04AtanReduced q11EdgeS005G031082F04AtanRatio q11EdgeS005G031082F04AtanIndex q11EdgeS005G031082F04AtanSeries q11EdgeS005G031082F04AtanShifted
    q11EdgeS005G031082F04AtanIndex_exact q11EdgeS005G031082F04AtanRatio_exact q11EdgeS005G031082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F04AtanSeries.lo = N3.frac (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00557765cc278b1d
  have hBridge5 : q11EdgeS005G031082F04AtanSeries.hi = N3.frac (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_092db37a3b27fc7d
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G031082F04AtanSeries.lo) = N3.frac (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G031082F04AtanSeries.hi) = N3.frac (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G031082F04AtanShifted.lo = N3.frac (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c3ee101e43806a3
  have hBridge17 : q11EdgeS005G031082F04AtanShifted.hi = N3.frac (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1046c44d2aeb5de5
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G031082F04AtanSeries.lo) = q11EdgeS005G031082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G031082F04AtanSeries.hi) = q11EdgeS005G031082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G031082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_75fc90ce16011d6c : q11EdgeS005G031082F04AtanPositive.lo = N3.frac (4326535583218804140895499595205330551244141407747971082944694758462381029346290455599516112885075110790622427337962121507142239469759766157402430053805783252691944731341311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed218e1ede61d0c9 : q11EdgeS005G031082F04AtanPositive.hi = N3.frac (4326535583221562242165916956395564157858259927312353961224053638151045357230578177930483940741472502801716265276546840454707047498501278736984231385158003637710741514043437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F04AtanPositive_exact : atanP q11EdgeS005G031082F04AtanMagnitude = q11EdgeS005G031082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082F04AtanMagnitude q11EdgeS005G031082F04AtanReduced q11EdgeS005G031082F04AtanShifted q11EdgeS005G031082F04AtanPositive
    q11EdgeS005G031082F04AtanReduced_exact q11EdgeS005G031082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F04AtanMagnitude = N3.frac (2030509169696891875861) (211271702365625000000) := by simp only [q11EdgeS005G031082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 211271702365625000000 < (2030509169696891875861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (2 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS005G031082F04AtanShifted.lo = N3.frac (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c3ee101e43806a3
  have hBridge24 : q11EdgeS005G031082F04AtanShifted.hi = N3.frac (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1046c44d2aeb5de5
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16029529537159901746251386342224646118663528384478011910146579857258179539272984162321305522924544826105551276558699587169346053586899588822771923257508787703253 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4326535583218804140895499595205330551244141407747971082944694758462381029346290455599516112885075110790622427337962121507142239469759766157402430053805783252691944731341311807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082F04AtanShifted.hi) = N3.frac (4326535583218804140895499595205330551244141407747971082944694758462381029346290455599516112885075110790622427337962121507142239469759766157402430053805783252691944731341311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16029529537015297807137990622355584690741630649677448255093483308574523205908674042072991451547425782003966413578217125483641027276189712216098977489927586132523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4326535583221562242165916956395564157858259927312353961224053638151045357230578177930483940741472502801716265276546840454707047498501278736984231385158003637710741514043437249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082F04AtanShifted.lo) = N3.frac (4326535583221562242165916956395564157858259927312353961224053638151045357230578177930483940741472502801716265276546840454707047498501278736984231385158003637710741514043437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082F04AtanPositive.lo = N3.frac (4326535583218804140895499595205330551244141407747971082944694758462381029346290455599516112885075110790622427337962121507142239469759766157402430053805783252691944731341311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75fc90ce16011d6c
  have hBridge46 : q11EdgeS005G031082F04AtanPositive.hi = N3.frac (4326535583221562242165916956395564157858259927312353961224053638151045357230578177930483940741472502801716265276546840454707047498501278736984231385158003637710741514043437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed218e1ede61d0c9
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4326535583218804140895499595205330551244141407747971082944694758462381029346290455599516112885075110790622427337962121507142239469759766157402430053805783252691944731341311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4326535583218804140895499595205330551244141407747971082944694758462381029346290455599516112885075110790622427337962121507142239469759766157402430053805783252691944731341311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082F04AtanShifted.hi) = q11EdgeS005G031082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4326535583221562242165916956395564157858259927312353961224053638151045357230578177930483940741472502801716265276546840454707047498501278736984231385158003637710741514043437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4326535583221562242165916956395564157858259927312353961224053638151045357230578177930483940741472502801716265276546840454707047498501278736984231385158003637710741514043437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082F04AtanShifted.lo) = q11EdgeS005G031082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082F04AtanValue_exact : atanI q11EdgeS005G031082F04AtanArgument = q11EdgeS005G031082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082F04AtanArgument q11EdgeS005G031082F04AtanMagnitude q11EdgeS005G031082F04AtanPositive q11EdgeS005G031082F04AtanValue
    q11EdgeS005G031082F04AtanMagnitude_exact q11EdgeS005G031082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F04AtanArgument = N3.frac (2030509169696891875861) (211271702365625000000) := by simp only [q11EdgeS005G031082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211271702365625000000 ≤ (2030509169696891875861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G031082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082F04AtanPositive.lo = N3.frac (4326535583218804140895499595205330551244141407747971082944694758462381029346290455599516112885075110790622427337962121507142239469759766157402430053805783252691944731341311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75fc90ce16011d6c
  have hBridge10 : q11EdgeS005G031082F04AtanPositive.hi = N3.frac (4326535583221562242165916956395564157858259927312353961224053638151045357230578177930483940741472502801716265276546840454707047498501278736984231385158003637710741514043437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed218e1ede61d0c9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1613116329395 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4326535583218804140895499595205330551244141407747971082944694758462381029346290455599516112885075110790622427337962121507142239469759766157402430053805783252691944731341311807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 873038595012941647245288193379444439814642061612302079209002361646461250552533100153927084540166623923266704836198762427690532650452248224386400446535317440112748749737951232 rfl
  have hInt13 : (4326535583218804140895499595205330551244141407747971082944694758462381029346290455599516112885075110790622427337962121507142239469759766157402430053805783252691944731341311807 : Int) * 1099511627776 < ((1613116329395 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2075959003640692563449594404492539636417330757667894989636494831871345686628438206340410941636240431253967108894320105544513293771735902377357270058733520959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS005G031082F04AtanPositive.lo) = N3.frac (1613116329395) 1099511627776 := root129_rdn_cert (1613116329395 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1613116329397 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4326535583221562242165916956395564157858259927312353961224053638151045357230578177930483940741472502801716265276546840454707047498501278736984231385158003637710741514043437249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 956605413766953793714687197496153713204590172174060878526564415446834067825503213534042323602723570882461538822131561390020995348631220803966508665173173945878453218101428223 rfl
  have hInt17 : (4326535583221562242165916956395564157858259927312353961224053638151045357230578177930483940741472502801716265276546840454707047498501278736984231385158003637710741514043437249 : Int) * 1099511627776 ≤ (1613116329397 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1992392184886680416980195400375830363027382647106136190318932778070972869355468092960295702573683484294772274908387306582182831073556929797777161840095664454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS005G031082F04AtanPositive.hi) = N3.frac (1613116329397) 1099511627776 := root129_rup_cert (1613116329397 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G031082F04AtanValue.lo = N3.frac (1613116329395) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G031082F04AtanValue.hi = N3.frac (1613116329397) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1613116329395 : Int) * 1099511627776 = (1613116329395 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G031082F04AtanPositive.lo) = q11EdgeS005G031082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1613116329397 : Int) * 1099511627776 = (1613116329397 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G031082F04AtanPositive.hi) = q11EdgeS005G031082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G031082F04 : EV := ⟨⟨((3202129909567 : Rat) / 1099511627776), ((1601064954789 : Rat) / 549755813888)⟩, ⟨((103107590839 : Rat) / 68719476736), ((824860726713 : Rat) / 549755813888)⟩, ⟨((1613116329395 : Rat) / 1099511627776), ((1613116329397 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G031082F04AtU_exact : edge q11EdgeS005G031082F04U q11EdgeS005G031082Y = q11EdgeS005G031082F04 := by
  refine q11Edge082_exact q11EdgeS005G031082F04U q11EdgeS005G031082Y q11EdgeS005G031082F04LogArgument q11EdgeS005G031082F04AtanArgument q11EdgeS005G031082F04LogValue q11EdgeS005G031082F04AtanValue q11EdgeS005G031082F04
    q11EdgeS005G031082F04LogArgument_exact q11EdgeS005G031082F04AtanArgument_exact q11EdgeS005G031082F04LogValue_exact q11EdgeS005G031082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F04U = N3.frac (2030509169696891875861) (455325664616049445000) := by simp only [q11EdgeS005G031082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (455325664616049445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 455325664616049445000 ≤ (2030509169696891875861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G031082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082F04LogValue.lo = N3.frac (103107590839) (34359738368) := by simp only [q11EdgeS005G031082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082F04LogValue.hi = N3.frac (824860726713) (274877906944) := by simp only [q11EdgeS005G031082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (103107590839 : Int) * (68719476736 : Int) = (103107590839 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.lo) = N3.frac (103107590839) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (824860726713 : Int) * (549755813888 : Int) = (824860726713 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.hi) = N3.frac (824860726713) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082F04AtanValue.lo = N3.frac (1613116329395) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082F04AtanValue.hi = N3.frac (1613116329397) (1099511627776) := by simp only [q11EdgeS005G031082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((103107590839 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (34388114103 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.lo) - (1 : Rat)) = N3.frac (34388114103) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (31289741416886348207903211520000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2030509169696891875861 : Int) * (34388114103 : Int) * (31289741416886348207903211520000 : Int) = (69825381014724507751561779367683 : Int) * 455325664616049445000 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.lo) - (1 : Rat))) = N3.frac (69825381014724507751561779367683) (31289741416886348207903211520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (1613116329395 : Int) * (12515896566754539283161284608 : Int) = (8520145825626748455626171875 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082F04AtanValue.lo) = N3.frac (8520145825626748455626171875) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (31289741416886348207903211520000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (31289741416886348207903211520000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((69825381014724507751561779367683 : Int) * 12515896566754539283161284608 + (8520145825626748455626171875 : Int) * 31289741416886348207903211520000) * (31289741416886348207903211520000 : Int) = (91125745578791378890627209055183 : Int) * 31289741416886348207903211520000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F04AtanValue.lo)) = N3.frac (91125745578791378890627209055183) (31289741416886348207903211520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((824860726713 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (275104912825 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.hi) - (1 : Rat)) = N3.frac (275104912825) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2030509169696891875861 : Int) * (275104912825 : Int) * (10012717253403631426529027686400 : Int) = (22344121924793062847287645072693 : Int) * 455325664616049445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.hi) - (1 : Rat))) = N3.frac (22344121924793062847287645072693) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (1613116329397 : Int) * (12515896566754539283161284608 : Int) = (8520145825637312040744453125 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082F04AtanValue.hi) = N3.frac (8520145825637312040744453125) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((22344121924793062847287645072693 : Int) * 12515896566754539283161284608 + (8520145825637312040744453125 : Int) * 10012717253403631426529027686400) * (10012717253403631426529027686400 : Int) = (29160238585302912479883207572693 : Int) * 10012717253403631426529027686400 * 12515896566754539283161284608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F04AtanValue.hi)) = N3.frac (29160238585302912479883207572693) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (31289741416886348207903211520000 : Nat) := by decide +kernel
  have hInt79 : (3202129909567 : Int) * 31289741416886348207903211520000 ≤ (91125745578791378890627209055183 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (91125745578791378890627209055183 : Int) * 1099511627776 < ((3202129909567 : Int)+1) * 31289741416886348207903211520000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F04AtanValue.lo))) = N3.frac (3202129909567) 1099511627776 := root129_rdn_cert (3202129909567 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10012717253403631426529027686400 : Nat) := by decide +kernel
  have hInt83 : ((3202129909578 : Int)-1) * 10012717253403631426529027686400 < (29160238585302912479883207572693 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (29160238585302912479883207572693 : Int) * 1099511627776 ≤ (3202129909578 : Int) * 10012717253403631426529027686400 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F04AtanValue.hi))) = N3.frac (3202129909578) 1099511627776 := root129_rup_cert (3202129909578 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082F04.g.lo = N3.frac (3202129909567) (1099511627776) := by simp only [q11EdgeS005G031082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3202129909567 : Int) * 1099511627776 = (3202129909567 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F04AtanValue.lo))) = q11EdgeS005G031082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082F04.g.hi = N3.frac (1601064954789) (549755813888) := by simp only [q11EdgeS005G031082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3202129909578 : Int) * 549755813888 = (1601064954789 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F04AtanValue.hi))) = q11EdgeS005G031082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082F04.l.lo = N3.frac (103107590839) (68719476736) := by simp only [q11EdgeS005G031082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (103107590839 : Int) * 68719476736 = (103107590839 : Int) * 68719476736 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.lo) = q11EdgeS005G031082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082F04.l.hi = N3.frac (824860726713) (549755813888) := by simp only [q11EdgeS005G031082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (824860726713 : Int) * 549755813888 = (824860726713 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F04LogValue.hi) = q11EdgeS005G031082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082F04.a.lo = N3.frac (1613116329395) (1099511627776) := by simp only [q11EdgeS005G031082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1613116329395 : Int) * 1099511627776 = (1613116329395 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082F04AtanValue.lo = q11EdgeS005G031082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082F04.a.hi = N3.frac (1613116329397) (1099511627776) := by simp only [q11EdgeS005G031082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1613116329397 : Int) * 1099511627776 = (1613116329397 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082F04AtanValue.hi = q11EdgeS005G031082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082F04_exact : edge (q11EdgeS005G031082X + frequencyEdge 4) q11EdgeS005G031082Y = q11EdgeS005G031082F04 := by
  rw [q11EdgeS005G031082F04U_exact]
  exact q11EdgeS005G031082F04AtU_exact

end Li2Lean.P0.Q11Data
end
