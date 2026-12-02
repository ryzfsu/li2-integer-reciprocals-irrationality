/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G006.Coordinates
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

def q11EdgeS005G006082F00U : Rat := ((16041304267215334710021 : Rat) / 9314763485464078645000)
def q11EdgeS005G006082F00LogArgument : Rat := ((370458698563991780605655018956553828157820441 : Rat) / 86764818790134910858443924638745036025000000)
def q11EdgeS005G006082F00AtanArgument : Rat := ((16041304267215334710021 : Rat) / 10636505815850000000000)
theorem q11EdgeS005G006082F00U_exact : q11EdgeS005G006082X + frequencyEdge 0 = q11EdgeS005G006082F00U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 2 + (1 : Int) * 9314763485464078645000) * (9314763485464078645000 : Int) = (16041304267215334710021 : Int) * 9314763485464078645000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X + frequencyEdge 0) = N3.frac (16041304267215334710021) (9314763485464078645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082F00U = N3.frac (16041304267215334710021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16041304267215334710021 : Int) * 9314763485464078645000 = (16041304267215334710021 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X + frequencyEdge 0) = q11EdgeS005G006082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082F00LogArgument_exact : q11EdgeS005G006082F00U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082F00LogArgument := by
  have hBridge1 : q11EdgeS005G006082F00U = N3.frac (16041304267215334710021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16041304267215334710021 : Int) * (16041304267215334710021 : Int) * (86764818790134910858443924638745036025000000 : Int) = (257323442593380906494432518956553828157820441 : Int) * 9314763485464078645000 * 9314763485464078645000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F00U * q11EdgeS005G006082F00U) = N3.frac (257323442593380906494432518956553828157820441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00U ^ 2) = (q11EdgeS005G006082F00U * q11EdgeS005G006082F00U) := pow_two q11EdgeS005G006082F00U
  have hBridge8 : (q11EdgeS005G006082F00U ^ 2) = N3.frac (257323442593380906494432518956553828157820441) (86764818790134910858443924638745036025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2127301163170000000 : Int) * (2127301163170000000 : Int) * (3470592751605396434337756985549801441 : Int) = (4525410238824434964448900000000000000 : Int) * 1862952697092815729 * 1862952697092815729 := by decide +kernel
  have hBridge14 : (q11EdgeS005G006082Y * q11EdgeS005G006082Y) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G006082Y ^ 2) = (q11EdgeS005G006082Y * q11EdgeS005G006082Y) := pow_two q11EdgeS005G006082Y
  have hBridge16 : (q11EdgeS005G006082Y ^ 2) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := hBridge15.trans hBridge14
  have hInt17 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((257323442593380906494432518956553828157820441 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 86764818790134910858443924638745036025000000) * (86764818790134910858443924638745036025000000 : Int) = (370458698563991780605655018956553828157820441 : Int) * 86764818790134910858443924638745036025000000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082F00U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (370458698563991780605655018956553828157820441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082F00LogArgument = N3.frac (370458698563991780605655018956553828157820441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (370458698563991780605655018956553828157820441 : Int) * 86764818790134910858443924638745036025000000 = (370458698563991780605655018956553828157820441 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082F00U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082F00AtanArgument_exact : q11EdgeS005G006082F00U / q11EdgeS005G006082Y = q11EdgeS005G006082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G006082F00U = N3.frac (16041304267215334710021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16041304267215334710021 : Int) * 1862952697092815729 * (10636505815850000000000 : Int) = (16041304267215334710021 : Int) * 9314763485464078645000 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F00U / q11EdgeS005G006082Y) = N3.frac (16041304267215334710021) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082F00AtanArgument = N3.frac (16041304267215334710021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16041304267215334710021 : Int) * 10636505815850000000000 = (16041304267215334710021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082F00U / q11EdgeS005G006082Y) = q11EdgeS005G006082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082F00LogK : Int := 2
def q11EdgeS005G006082F00LogDown : Rat := ((293410719605 : Rat) / 274877906944)
def q11EdgeS005G006082F00LogUp : Rat := ((1173642878421 : Rat) / 1099511627776)
def q11EdgeS005G006082F00LogY : Rat := ((18532812661 : Rat) / 568288626549)
theorem q11EdgeS005G006082F00LogK_exact : logRed q11EdgeS005G006082F00LogArgument = q11EdgeS005G006082F00LogK := by
  have hBridge1 : q11EdgeS005G006082F00LogArgument = N3.frac (370458698563991780605655018956553828157820441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (86764818790134910858443924638745036025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (9823754464735985950399621575937352327349161 : Int) * 370458698563991780605655018956553828157820441 + (-41944365755214162320036542929682033225246438 : Int) * 86764818790134910858443924638745036025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082F00LogArgument.num = (370458698563991780605655018956553828157820441 : Int) ∧ q11EdgeS005G006082F00LogArgument.den = (86764818790134910858443924638745036025000000 : Nat) := N3.canonical hInt2 (9823754464735985950399621575937352327349161) (-41944365755214162320036542929682033225246438) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 370458698563991780605655018956553828157820441 := by decide +kernel
  have hInt6 : (370458698563991780605655018956553828157820441 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 370458698563991780605655018956553828157820441 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 86764818790134910858443924638745036025000000 := by decide +kernel
  have hInt9 : (86764818790134910858443924638745036025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 86764818790134910858443924638745036025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (694118550321079286867551397109960288200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (370458698563991780605655018956553828157820441 : Int) * 1 * (694118550321079286867551397109960288200000000 : Int) = (370458698563991780605655018956553828157820441 : Int) * 86764818790134910858443924638745036025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082F00LogArgument / pow2z (3 : Int)) = N3.frac (370458698563991780605655018956553828157820441) (694118550321079286867551397109960288200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (694118550321079286867551397109960288200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (370458698563991780605655018956553828157820441 : Int) * 3 ≤ (4 : Int) * 694118550321079286867551397109960288200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (694118550321079286867551397109960288200000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (370458698563991780605655018956553828157820441 : Int) * 3 < (2 : Int) * 694118550321079286867551397109960288200000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G006082F00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 145 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 370458698563991780605655018956553828157820441 : Int) - (Nat.log2 86764818790134910858443924638745036025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G006082F00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS005G006082F00LogDown_exact : rdn (q11EdgeS005G006082F00LogArgument / pow2z q11EdgeS005G006082F00LogK) = q11EdgeS005G006082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G006082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G006082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F00LogArgument = N3.frac (370458698563991780605655018956553828157820441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (347059275160539643433775698554980144100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (370458698563991780605655018956553828157820441 : Int) * 1 * (347059275160539643433775698554980144100000000 : Int) = (370458698563991780605655018956553828157820441 : Int) * 86764818790134910858443924638745036025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F00LogArgument / pow2z q11EdgeS005G006082F00LogK) = N3.frac (370458698563991780605655018956553828157820441) (347059275160539643433775698554980144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (347059275160539643433775698554980144100000000 : Nat) := by decide +kernel
  have hInt17 : (1173642878420 : Int) * 347059275160539643433775698554980144100000000 ≤ (370458698563991780605655018956553828157820441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (370458698563991780605655018956553828157820441 : Int) * 1099511627776 < ((1173642878420 : Int)+1) * 347059275160539643433775698554980144100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082F00LogArgument / pow2z q11EdgeS005G006082F00LogK)) = N3.frac (1173642878420) 1099511627776 := root129_rdn_cert (1173642878420 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082F00LogDown = N3.frac (293410719605) (274877906944) := by simp only [q11EdgeS005G006082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1173642878420 : Int) * 274877906944 = (293410719605 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082F00LogArgument / pow2z q11EdgeS005G006082F00LogK)) = q11EdgeS005G006082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082F00LogUp_exact : rup (q11EdgeS005G006082F00LogArgument / pow2z q11EdgeS005G006082F00LogK) = q11EdgeS005G006082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G006082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G006082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F00LogArgument = N3.frac (370458698563991780605655018956553828157820441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (347059275160539643433775698554980144100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (370458698563991780605655018956553828157820441 : Int) * 1 * (347059275160539643433775698554980144100000000 : Int) = (370458698563991780605655018956553828157820441 : Int) * 86764818790134910858443924638745036025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F00LogArgument / pow2z q11EdgeS005G006082F00LogK) = N3.frac (370458698563991780605655018956553828157820441) (347059275160539643433775698554980144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (347059275160539643433775698554980144100000000 : Nat) := by decide +kernel
  have hInt17 : ((1173642878421 : Int)-1) * 347059275160539643433775698554980144100000000 < (370458698563991780605655018956553828157820441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (370458698563991780605655018956553828157820441 : Int) * 1099511627776 ≤ (1173642878421 : Int) * 347059275160539643433775698554980144100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082F00LogArgument / pow2z q11EdgeS005G006082F00LogK)) = N3.frac (1173642878421) 1099511627776 := root129_rup_cert (1173642878421 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082F00LogUp = N3.frac (1173642878421) (1099511627776) := by simp only [q11EdgeS005G006082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1173642878421 : Int) * 1099511627776 = (1173642878421 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082F00LogArgument / pow2z q11EdgeS005G006082F00LogK)) = q11EdgeS005G006082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082F00LogY_exact : logCoordinate q11EdgeS005G006082F00LogDown = q11EdgeS005G006082F00LogY := by
  have hBridge1 : q11EdgeS005G006082F00LogDown = N3.frac (293410719605) (274877906944) := by simp only [q11EdgeS005G006082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((293410719605 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (18532812661 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082F00LogDown - (1 : Rat)) = N3.frac (18532812661) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((293410719605 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (568288626549 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082F00LogDown + (1 : Rat)) = N3.frac (568288626549) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18532812661 : Int) * 274877906944 * (568288626549 : Int) = (18532812661 : Int) * 274877906944 * (568288626549 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082F00LogDown - (1 : Rat)) / (q11EdgeS005G006082F00LogDown + (1 : Rat))) = N3.frac (18532812661) (568288626549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082F00LogDown = ((q11EdgeS005G006082F00LogDown - (1 : Rat)) / (q11EdgeS005G006082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082F00LogDown = N3.frac (18532812661) (568288626549) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18532812661 : Int) * 568288626549 = (18532812661 : Int) * 568288626549 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082F00LogDown = q11EdgeS005G006082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082F00LogH0 : Rat := ((5857231971880601749147803870812065669793345360185112038751686331937374158106259504350903834377978996796376278107692532 : Rat) / 5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335)
def q11EdgeS005G006082F00LogH1 : Rat := ((6047229626160527595810929671189115936202813421799218340052782351544488310630566149816110777757 : Rat) / 18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335)
def q11EdgeS005G006082F00LogH2 : Rat := ((11236281046378312487387486074316560743163084540254462257295881521735072 : Rat) / 56138723832852411367169503984836266214428312649989737225053233513380335)
def q11EdgeS005G006082F00LogH3 : Rat := ((4970681845842546429252785924050993283844093281 : Rat) / 34765990149168015311968920821817661291631886267)
def q11EdgeS005G006082F00LogH4 : Rat := ((11971591851921165526100 : Rat) / 107650654354982929216467)
def q11EdgeS005G006082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082F00LogP1 : Rat := ((343465145127721900921 : Rat) / 322951963064948787649401)
def q11EdgeS005G006082F00LogP2 : Rat := ((117968305917607067455326681064873740648241 : Rat) / 104297970447504045935906762465452983874895658801)
def q11EdgeS005G006082F00LogP3 : Rat := ((40518001312462405756795387393254211691096059736394287314929961 : Rat) / 33683234299711446820301702390901759728656987589993842335031940108028201)
def q11EdgeS005G006082F00LogP4 : Rat := ((13916521201070126649453833816961950331454030255665456469339328261937236602896394081 : Rat) / 10878066639468427316063521997844032465398936460750864692604798520645302894793720554835808757601)
def q11EdgeS005G006082F00LogP5 : Rat := ((4779839973998569746831099837843203991609270032057417839913060165788067109312960281923474611441652848601 : Rat) / 3513092975567659118448403894610839588723069880849957127702487772995778413140770177627694691395323805764091022981847001)
def q11EdgeS005G006082F00LogP6 : Rat := ((1641708430356705235465237537714762333453125581454266569090898012368596218718602094829855875831664206311015270246494335461521 : Rat) / 1134560272889257681280507739580742320476789887309985870291149654412608715662367150522232064305521634026212089726081597225879523149972211296401)
theorem q11EdgeS005G006082F00LogH6_exact : hsum (q11EdgeS005G006082F00LogY ^ 2) 6 0 = q11EdgeS005G006082F00LogH6 := by
  have hBridge1 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge8 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082F00LogH5_exact : hsum (q11EdgeS005G006082F00LogY ^ 2) 5 1 = q11EdgeS005G006082F00LogH5 := by
  have hBridge1 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge8 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (343465145127721900921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 322951963064948787649401 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH6)) = q11EdgeS005G006082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F00LogY ^ 2) 5 0 q11EdgeS005G006082F00LogH6 q11EdgeS005G006082F00LogH5 q11EdgeS005G006082F00LogH6_exact hBridge32
theorem q11EdgeS005G006082F00LogH4_exact : hsum (q11EdgeS005G006082F00LogY ^ 2) 4 2 = q11EdgeS005G006082F00LogH4 := by
  have hBridge1 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge8 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F00LogH4 = N3.frac (11971591851921165526100) (107650654354982929216467) := by simp only [q11EdgeS005G006082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (343465145127721900921 : Int) * (1 : Int) * (322951963064948787649401 : Int) = (31224104102520172811 : Int) * 322951963064948787649401 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH5) = N3.frac (31224104102520172811) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (107650654354982929216467 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 322951963064948787649401 + (31224104102520172811 : Int) * 9) * (107650654354982929216467 : Int) = (11971591851921165526100 : Int) * 9 * 322951963064948787649401 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH5)) = N3.frac (11971591851921165526100) (107650654354982929216467) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107650654354982929216467 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (107650654354982929216467 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11971591851921165526100 : Int) * 107650654354982929216467 = (11971591851921165526100 : Int) * 107650654354982929216467 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH5)) = q11EdgeS005G006082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F00LogY ^ 2) 4 1 q11EdgeS005G006082F00LogH5 q11EdgeS005G006082F00LogH4 q11EdgeS005G006082F00LogH5_exact hBridge32
theorem q11EdgeS005G006082F00LogH3_exact : hsum (q11EdgeS005G006082F00LogY ^ 2) 3 3 = q11EdgeS005G006082F00LogH3 := by
  have hBridge1 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge8 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F00LogH3 = N3.frac (4970681845842546429252785924050993283844093281) (34765990149168015311968920821817661291631886267) := by simp only [q11EdgeS005G006082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F00LogH4 = N3.frac (11971591851921165526100) (107650654354982929216467) := by simp only [q11EdgeS005G006082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (107650654354982929216467 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (34765990149168015311968920821817661291631886267 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (343465145127721900921 : Int) * (11971591851921165526100 : Int) * (34765990149168015311968920821817661291631886267 : Int) = (4111824532829956114368663791327385039538100 : Int) * 322951963064948787649401 * 107650654354982929216467 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH4) = N3.frac (4111824532829956114368663791327385039538100) (34765990149168015311968920821817661291631886267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34765990149168015311968920821817661291631886267 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34765990149168015311968920821817661291631886267 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 34765990149168015311968920821817661291631886267 + (4111824532829956114368663791327385039538100 : Int) * 7) * (34765990149168015311968920821817661291631886267 : Int) = (4970681845842546429252785924050993283844093281 : Int) * 7 * 34765990149168015311968920821817661291631886267 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH4)) = N3.frac (4970681845842546429252785924050993283844093281) (34765990149168015311968920821817661291631886267) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34765990149168015311968920821817661291631886267 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34765990149168015311968920821817661291631886267 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4970681845842546429252785924050993283844093281 : Int) * 34765990149168015311968920821817661291631886267 = (4970681845842546429252785924050993283844093281 : Int) * 34765990149168015311968920821817661291631886267 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH4)) = q11EdgeS005G006082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F00LogY ^ 2) 3 2 q11EdgeS005G006082F00LogH4 q11EdgeS005G006082F00LogH3 q11EdgeS005G006082F00LogH4_exact hBridge32
theorem q11EdgeS005G006082F00LogH2_exact : hsum (q11EdgeS005G006082F00LogY ^ 2) 2 4 = q11EdgeS005G006082F00LogH2 := by
  have hBridge1 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge8 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F00LogH2 = N3.frac (11236281046378312487387486074316560743163084540254462257295881521735072) (56138723832852411367169503984836266214428312649989737225053233513380335) := by simp only [q11EdgeS005G006082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F00LogH3 = N3.frac (4970681845842546429252785924050993283844093281) (34765990149168015311968920821817661291631886267) := by simp only [q11EdgeS005G006082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34765990149168015311968920821817661291631886267 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11227744766570482273433900796967253242885662529997947445010646702676067 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (343465145127721900921 : Int) * (4970681845842546429252785924050993283844093281 : Int) * (11227744766570482273433900796967253242885662529997947445010646702676067 : Int) = (1707255961566042790717055469861500055484402051302962457046963811801 : Int) * 322951963064948787649401 * 34765990149168015311968920821817661291631886267 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH3) = N3.frac (1707255961566042790717055469861500055484402051302962457046963811801) (11227744766570482273433900796967253242885662529997947445010646702676067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11227744766570482273433900796967253242885662529997947445010646702676067 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (56138723832852411367169503984836266214428312649989737225053233513380335 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11227744766570482273433900796967253242885662529997947445010646702676067 + (1707255961566042790717055469861500055484402051302962457046963811801 : Int) * 5) * (56138723832852411367169503984836266214428312649989737225053233513380335 : Int) = (11236281046378312487387486074316560743163084540254462257295881521735072 : Int) * 5 * 11227744766570482273433900796967253242885662529997947445010646702676067 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH3)) = N3.frac (11236281046378312487387486074316560743163084540254462257295881521735072) (56138723832852411367169503984836266214428312649989737225053233513380335) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56138723832852411367169503984836266214428312649989737225053233513380335 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56138723832852411367169503984836266214428312649989737225053233513380335 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11236281046378312487387486074316560743163084540254462257295881521735072 : Int) * 56138723832852411367169503984836266214428312649989737225053233513380335 = (11236281046378312487387486074316560743163084540254462257295881521735072 : Int) * 56138723832852411367169503984836266214428312649989737225053233513380335 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH3)) = q11EdgeS005G006082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F00LogY ^ 2) 2 3 q11EdgeS005G006082F00LogH3 q11EdgeS005G006082F00LogH2 q11EdgeS005G006082F00LogH3_exact hBridge32
theorem q11EdgeS005G006082F00LogH1_exact : hsum (q11EdgeS005G006082F00LogY ^ 2) 1 5 = q11EdgeS005G006082F00LogH1 := by
  have hBridge1 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge8 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F00LogH1 = N3.frac (6047229626160527595810929671189115936202813421799218340052782351544488310630566149816110777757) (18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335) := by simp only [q11EdgeS005G006082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F00LogH2 = N3.frac (11236281046378312487387486074316560743163084540254462257295881521735072) (56138723832852411367169503984836266214428312649989737225053233513380335) := by simp only [q11EdgeS005G006082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56138723832852411367169503984836266214428312649989737225053233513380335 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (343465145127721900921 : Int) * (11236281046378312487387486074316560743163084540254462257295881521735072 : Int) * (18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 : Int) = (3859270900290197997861894609097899870070943604293510827894284519320035745165841573994801312 : Int) * 322951963064948787649401 * 56138723832852411367169503984836266214428312649989737225053233513380335 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH2) = N3.frac (3859270900290197997861894609097899870070943604293510827894284519320035745165841573994801312) (18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 + (3859270900290197997861894609097899870070943604293510827894284519320035745165841573994801312 : Int) * 3) * (18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 : Int) = (6047229626160527595810929671189115936202813421799218340052782351544488310630566149816110777757 : Int) * 3 * 18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH2)) = N3.frac (6047229626160527595810929671189115936202813421799218340052782351544488310630566149816110777757) (18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6047229626160527595810929671189115936202813421799218340052782351544488310630566149816110777757 : Int) * 18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 = (6047229626160527595810929671189115936202813421799218340052782351544488310630566149816110777757 : Int) * 18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH2)) = q11EdgeS005G006082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F00LogY ^ 2) 1 4 q11EdgeS005G006082F00LogH2 q11EdgeS005G006082F00LogH1 q11EdgeS005G006082F00LogH2_exact hBridge32
theorem q11EdgeS005G006082F00LogH0_exact : hsum (q11EdgeS005G006082F00LogY ^ 2) 0 6 = q11EdgeS005G006082F00LogH0 := by
  have hBridge1 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge8 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F00LogH0 = N3.frac (5857231971880601749147803870812065669793345360185112038751686331937374158106259504350903834377978996796376278107692532) (5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335) := by simp only [q11EdgeS005G006082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F00LogH1 = N3.frac (6047229626160527595810929671189115936202813421799218340052782351544488310630566149816110777757) (18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335) := by simp only [q11EdgeS005G006082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (343465145127721900921 : Int) * (6047229626160527595810929671189115936202813421799218340052782351544488310630566149816110777757 : Int) * (5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 : Int) = (2077012601169885067130713127333021921562225435183492580873376944410136204975874971412682052439320522891239804614197 : Int) * 322951963064948787649401 * 18130111065780712193439203329740054108998227434584774487674664201075504824656200924726347929335 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH1) = N3.frac (2077012601169885067130713127333021921562225435183492580873376944410136204975874971412682052439320522891239804614197) (5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 + (2077012601169885067130713127333021921562225435183492580873376944410136204975874971412682052439320522891239804614197 : Int) * 1) * (5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 : Int) = (5857231971880601749147803870812065669793345360185112038751686331937374158106259504350903834377978996796376278107692532 : Int) * 1 * 5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH1)) = N3.frac (5857231971880601749147803870812065669793345360185112038751686331937374158106259504350903834377978996796376278107692532) (5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5857231971880601749147803870812065669793345360185112038751686331937374158106259504350903834377978996796376278107692532 : Int) * 5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 = (5857231971880601749147803870812065669793345360185112038751686331937374158106259504350903834377978996796376278107692532 : Int) * 5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082F00LogY ^ 2) * q11EdgeS005G006082F00LogH1)) = q11EdgeS005G006082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F00LogY ^ 2) 0 5 q11EdgeS005G006082F00LogH1 q11EdgeS005G006082F00LogH0 q11EdgeS005G006082F00LogH1_exact hBridge32
theorem q11EdgeS005G006082F00LogP0_exact : (q11EdgeS005G006082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082F00LogP0 := by
  have hBridge1 : q11EdgeS005G006082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082F00LogP1_exact : (q11EdgeS005G006082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082F00LogP1 := by
  have hBridge1 : q11EdgeS005G006082F00LogP1 = N3.frac (343465145127721900921) (322951963064948787649401) := by simp only [q11EdgeS005G006082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge10 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (343465145127721900921 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 1 * 322951963064948787649401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F00LogP0 * (q11EdgeS005G006082F00LogY ^ 2)) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (343465145127721900921 : Int) * 322951963064948787649401 = (343465145127721900921 : Int) * 322951963064948787649401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F00LogP0 * (q11EdgeS005G006082F00LogY ^ 2)) = q11EdgeS005G006082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F00LogY ^ 2) 0 q11EdgeS005G006082F00LogP0 q11EdgeS005G006082F00LogP1 q11EdgeS005G006082F00LogP0_exact hBridge19
theorem q11EdgeS005G006082F00LogP2_exact : (q11EdgeS005G006082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082F00LogP2 := by
  have hBridge1 : q11EdgeS005G006082F00LogP2 = N3.frac (117968305917607067455326681064873740648241) (104297970447504045935906762465452983874895658801) := by simp only [q11EdgeS005G006082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F00LogP1 = N3.frac (343465145127721900921) (322951963064948787649401) := by simp only [q11EdgeS005G006082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge10 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge9.trans hBridge8
  have hInt11 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (104297970447504045935906762465452983874895658801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (343465145127721900921 : Int) * (343465145127721900921 : Int) * (104297970447504045935906762465452983874895658801 : Int) = (117968305917607067455326681064873740648241 : Int) * 322951963064948787649401 * 322951963064948787649401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F00LogP1 * (q11EdgeS005G006082F00LogY ^ 2)) = N3.frac (117968305917607067455326681064873740648241) (104297970447504045935906762465452983874895658801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (104297970447504045935906762465452983874895658801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (104297970447504045935906762465452983874895658801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (117968305917607067455326681064873740648241 : Int) * 104297970447504045935906762465452983874895658801 = (117968305917607067455326681064873740648241 : Int) * 104297970447504045935906762465452983874895658801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F00LogP1 * (q11EdgeS005G006082F00LogY ^ 2)) = q11EdgeS005G006082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F00LogY ^ 2) 1 q11EdgeS005G006082F00LogP1 q11EdgeS005G006082F00LogP2 q11EdgeS005G006082F00LogP1_exact hBridge19
theorem q11EdgeS005G006082F00LogP3_exact : (q11EdgeS005G006082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082F00LogP3 := by
  have hBridge1 : q11EdgeS005G006082F00LogP3 = N3.frac (40518001312462405756795387393254211691096059736394287314929961) (33683234299711446820301702390901759728656987589993842335031940108028201) := by simp only [q11EdgeS005G006082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F00LogP2 = N3.frac (117968305917607067455326681064873740648241) (104297970447504045935906762465452983874895658801) := by simp only [q11EdgeS005G006082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge10 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge9.trans hBridge8
  have hInt11 : (104297970447504045935906762465452983874895658801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33683234299711446820301702390901759728656987589993842335031940108028201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117968305917607067455326681064873740648241 : Int) * (343465145127721900921 : Int) * (33683234299711446820301702390901759728656987589993842335031940108028201 : Int) = (40518001312462405756795387393254211691096059736394287314929961 : Int) * 104297970447504045935906762465452983874895658801 * 322951963064948787649401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F00LogP2 * (q11EdgeS005G006082F00LogY ^ 2)) = N3.frac (40518001312462405756795387393254211691096059736394287314929961) (33683234299711446820301702390901759728656987589993842335031940108028201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33683234299711446820301702390901759728656987589993842335031940108028201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33683234299711446820301702390901759728656987589993842335031940108028201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40518001312462405756795387393254211691096059736394287314929961 : Int) * 33683234299711446820301702390901759728656987589993842335031940108028201 = (40518001312462405756795387393254211691096059736394287314929961 : Int) * 33683234299711446820301702390901759728656987589993842335031940108028201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F00LogP2 * (q11EdgeS005G006082F00LogY ^ 2)) = q11EdgeS005G006082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F00LogY ^ 2) 2 q11EdgeS005G006082F00LogP2 q11EdgeS005G006082F00LogP3 q11EdgeS005G006082F00LogP2_exact hBridge19
theorem q11EdgeS005G006082F00LogP4_exact : (q11EdgeS005G006082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082F00LogP4 := by
  have hBridge1 : q11EdgeS005G006082F00LogP4 = N3.frac (13916521201070126649453833816961950331454030255665456469339328261937236602896394081) (10878066639468427316063521997844032465398936460750864692604798520645302894793720554835808757601) := by simp only [q11EdgeS005G006082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F00LogP3 = N3.frac (40518001312462405756795387393254211691096059736394287314929961) (33683234299711446820301702390901759728656987589993842335031940108028201) := by simp only [q11EdgeS005G006082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge10 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge9.trans hBridge8
  have hInt11 : (33683234299711446820301702390901759728656987589993842335031940108028201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10878066639468427316063521997844032465398936460750864692604798520645302894793720554835808757601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40518001312462405756795387393254211691096059736394287314929961 : Int) * (343465145127721900921 : Int) * (10878066639468427316063521997844032465398936460750864692604798520645302894793720554835808757601 : Int) = (13916521201070126649453833816961950331454030255665456469339328261937236602896394081 : Int) * 33683234299711446820301702390901759728656987589993842335031940108028201 * 322951963064948787649401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F00LogP3 * (q11EdgeS005G006082F00LogY ^ 2)) = N3.frac (13916521201070126649453833816961950331454030255665456469339328261937236602896394081) (10878066639468427316063521997844032465398936460750864692604798520645302894793720554835808757601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10878066639468427316063521997844032465398936460750864692604798520645302894793720554835808757601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10878066639468427316063521997844032465398936460750864692604798520645302894793720554835808757601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13916521201070126649453833816961950331454030255665456469339328261937236602896394081 : Int) * 10878066639468427316063521997844032465398936460750864692604798520645302894793720554835808757601 = (13916521201070126649453833816961950331454030255665456469339328261937236602896394081 : Int) * 10878066639468427316063521997844032465398936460750864692604798520645302894793720554835808757601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F00LogP3 * (q11EdgeS005G006082F00LogY ^ 2)) = q11EdgeS005G006082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F00LogY ^ 2) 3 q11EdgeS005G006082F00LogP3 q11EdgeS005G006082F00LogP4 q11EdgeS005G006082F00LogP3_exact hBridge19
theorem q11EdgeS005G006082F00LogP5_exact : (q11EdgeS005G006082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082F00LogP5 := by
  have hBridge1 : q11EdgeS005G006082F00LogP5 = N3.frac (4779839973998569746831099837843203991609270032057417839913060165788067109312960281923474611441652848601) (3513092975567659118448403894610839588723069880849957127702487772995778413140770177627694691395323805764091022981847001) := by simp only [q11EdgeS005G006082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F00LogP4 = N3.frac (13916521201070126649453833816961950331454030255665456469339328261937236602896394081) (10878066639468427316063521997844032465398936460750864692604798520645302894793720554835808757601) := by simp only [q11EdgeS005G006082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge10 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge9.trans hBridge8
  have hInt11 : (10878066639468427316063521997844032465398936460750864692604798520645302894793720554835808757601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3513092975567659118448403894610839588723069880849957127702487772995778413140770177627694691395323805764091022981847001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13916521201070126649453833816961950331454030255665456469339328261937236602896394081 : Int) * (343465145127721900921 : Int) * (3513092975567659118448403894610839588723069880849957127702487772995778413140770177627694691395323805764091022981847001 : Int) = (4779839973998569746831099837843203991609270032057417839913060165788067109312960281923474611441652848601 : Int) * 10878066639468427316063521997844032465398936460750864692604798520645302894793720554835808757601 * 322951963064948787649401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F00LogP4 * (q11EdgeS005G006082F00LogY ^ 2)) = N3.frac (4779839973998569746831099837843203991609270032057417839913060165788067109312960281923474611441652848601) (3513092975567659118448403894610839588723069880849957127702487772995778413140770177627694691395323805764091022981847001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3513092975567659118448403894610839588723069880849957127702487772995778413140770177627694691395323805764091022981847001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3513092975567659118448403894610839588723069880849957127702487772995778413140770177627694691395323805764091022981847001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4779839973998569746831099837843203991609270032057417839913060165788067109312960281923474611441652848601 : Int) * 3513092975567659118448403894610839588723069880849957127702487772995778413140770177627694691395323805764091022981847001 = (4779839973998569746831099837843203991609270032057417839913060165788067109312960281923474611441652848601 : Int) * 3513092975567659118448403894610839588723069880849957127702487772995778413140770177627694691395323805764091022981847001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F00LogP4 * (q11EdgeS005G006082F00LogY ^ 2)) = q11EdgeS005G006082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F00LogY ^ 2) 4 q11EdgeS005G006082F00LogP4 q11EdgeS005G006082F00LogP5 q11EdgeS005G006082F00LogP4_exact hBridge19
theorem q11EdgeS005G006082F00LogP6_exact : (q11EdgeS005G006082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082F00LogP6 := by
  have hBridge1 : q11EdgeS005G006082F00LogP6 = N3.frac (1641708430356705235465237537714762333453125581454266569090898012368596218718602094829855875831664206311015270246494335461521) (1134560272889257681280507739580742320476789887309985870291149654412608715662367150522232064305521634026212089726081597225879523149972211296401) := by simp only [q11EdgeS005G006082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F00LogP5 = N3.frac (4779839973998569746831099837843203991609270032057417839913060165788067109312960281923474611441652848601) (3513092975567659118448403894610839588723069880849957127702487772995778413140770177627694691395323805764091022981847001) := by simp only [q11EdgeS005G006082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge10 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge9.trans hBridge8
  have hInt11 : (3513092975567659118448403894610839588723069880849957127702487772995778413140770177627694691395323805764091022981847001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1134560272889257681280507739580742320476789887309985870291149654412608715662367150522232064305521634026212089726081597225879523149972211296401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4779839973998569746831099837843203991609270032057417839913060165788067109312960281923474611441652848601 : Int) * (343465145127721900921 : Int) * (1134560272889257681280507739580742320476789887309985870291149654412608715662367150522232064305521634026212089726081597225879523149972211296401 : Int) = (1641708430356705235465237537714762333453125581454266569090898012368596218718602094829855875831664206311015270246494335461521 : Int) * 3513092975567659118448403894610839588723069880849957127702487772995778413140770177627694691395323805764091022981847001 * 322951963064948787649401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F00LogP5 * (q11EdgeS005G006082F00LogY ^ 2)) = N3.frac (1641708430356705235465237537714762333453125581454266569090898012368596218718602094829855875831664206311015270246494335461521) (1134560272889257681280507739580742320476789887309985870291149654412608715662367150522232064305521634026212089726081597225879523149972211296401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1134560272889257681280507739580742320476789887309985870291149654412608715662367150522232064305521634026212089726081597225879523149972211296401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1134560272889257681280507739580742320476789887309985870291149654412608715662367150522232064305521634026212089726081597225879523149972211296401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1641708430356705235465237537714762333453125581454266569090898012368596218718602094829855875831664206311015270246494335461521 : Int) * 1134560272889257681280507739580742320476789887309985870291149654412608715662367150522232064305521634026212089726081597225879523149972211296401 = (1641708430356705235465237537714762333453125581454266569090898012368596218718602094829855875831664206311015270246494335461521 : Int) * 1134560272889257681280507739580742320476789887309985870291149654412608715662367150522232064305521634026212089726081597225879523149972211296401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F00LogP5 * (q11EdgeS005G006082F00LogY ^ 2)) = q11EdgeS005G006082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F00LogY ^ 2) 5 q11EdgeS005G006082F00LogP5 q11EdgeS005G006082F00LogP6 q11EdgeS005G006082F00LogP5_exact hBridge19
def q11EdgeS005G006082F00LogPositive : QI := ⟨((1595985919219 : Rat) / 1099511627776), ((1595985919221 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082F00LogPositive_exact : logPos q11EdgeS005G006082F00LogArgument q11EdgeS005G006082F00LogK = q11EdgeS005G006082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082F00LogArgument q11EdgeS005G006082F00LogK q11EdgeS005G006082F00LogDown q11EdgeS005G006082F00LogUp q11EdgeS005G006082F00LogY q11EdgeS005G006082F00LogH0 q11EdgeS005G006082F00LogP6 q11EdgeS005G006082F00LogPositive
    q11EdgeS005G006082F00LogDown_exact q11EdgeS005G006082F00LogUp_exact q11EdgeS005G006082F00LogY_exact q11EdgeS005G006082F00LogH0_exact q11EdgeS005G006082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F00LogDown = N3.frac (293410719605) (274877906944) := by simp only [q11EdgeS005G006082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082F00LogUp = N3.frac (1173642878421) (1099511627776) := by simp only [q11EdgeS005G006082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082F00LogY = N3.frac (18532812661) (568288626549) := by simp only [q11EdgeS005G006082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082F00LogH0 = N3.frac (5857231971880601749147803870812065669793345360185112038751686331937374158106259504350903834377978996796376278107692532) (5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335) := by simp only [q11EdgeS005G006082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082F00LogP6 = N3.frac (1641708430356705235465237537714762333453125581454266569090898012368596218718602094829855875831664206311015270246494335461521) (1134560272889257681280507739580742320476789887309985870291149654412608715662367150522232064305521634026212089726081597225879523149972211296401) := by simp only [q11EdgeS005G006082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (293410719605 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (568288626549 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 568288626549 ≤ (18532812661 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G006082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18532812661 : Int) * (5857231971880601749147803870812065669793345360185112038751686331937374158106259504350903834377978996796376278107692532 : Int) * (3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915 : Int) = (108550982846882812076905165537330658996709556144784249695480775087629616456445901925586015168553656211419960725834301278544747652 : Int) * 568288626549 * 5855154959279431864080673157684732647871783134749928546170812954992964021901283629379491152325539676273485038303078335 := by decide +kernel
  have hBridge21 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogH0) = N3.frac (108550982846882812076905165537330658996709556144784249695480775087629616456445901925586015168553656211419960725834301278544747652) (3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (108550982846882812076905165537330658996709556144784249695480775087629616456445901925586015168553656211419960725834301278544747652 : Int) * (3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915 : Int) = (217101965693765624153810331074661317993419112289568499390961550175259232912891803851172030337107312422839921451668602557089495304 : Int) * 1 * 3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogH0)) = N3.frac (217101965693765624153810331074661317993419112289568499390961550175259232912891803851172030337107312422839921451668602557089495304) (3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1134560272889257681280507739580742320476789887309985870291149654412608715662367150522232064305521634026212089726081597225879523149972211296401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (644757699217294887671048130931704618393634123891844354440353899856357404371913492776454007914033936917762293535414064510999282729440758105148147036750149 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18532812661 : Int) * (1641708430356705235465237537714762333453125581454266569090898012368596218718602094829855875831664206311015270246494335461521 : Int) * (644757699217294887671048130931704618393634123891844354440353899856357404371913492776454007914033936917762293535414064510999282729440758105148147036750149 : Int) = (30425474783785183534075140464332612380025989625998618264116825943484454601064834099283875616418310307421299904188566811106057667117381 : Int) * 568288626549 * 1134560272889257681280507739580742320476789887309985870291149654412608715662367150522232064305521634026212089726081597225879523149972211296401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogP6) = N3.frac (30425474783785183534075140464332612380025989625998618264116825943484454601064834099283875616418310307421299904188566811106057667117381) (644757699217294887671048130931704618393634123891844354440353899856357404371913492776454007914033936917762293535414064510999282729440758105148147036750149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (568288626549 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (18532812661 : Int) * (18532812661 : Int) * (322951963064948787649401 : Int) = (343465145127721900921 : Int) * 568288626549 * 568288626549 := by decide +kernel
  have hBridge36 : (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) = N3.frac (343465145127721900921) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G006082F00LogY ^ 2) = (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogY) := pow_two q11EdgeS005G006082F00LogY
  have hBridge38 : (q11EdgeS005G006082F00LogY ^ 2) = N3.frac (343465145127721900921) (322951963064948787649401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 322951963064948787649401 - (343465145127721900921 : Int) * 1) * (322951963064948787649401 : Int) = (322608497919821065748480 : Int) * 1 * 322951963064948787649401 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G006082F00LogY ^ 2)) = N3.frac (322608497919821065748480) (322951963064948787649401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (644757699217294887671048130931704618393634123891844354440353899856357404371913492776454007914033936917762293535414064510999282729440758105148147036750149 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (322951963064948787649401 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (644071987959706562873588173401924755401295513254718689172204310942018234750797223623392525710892117922547016473649234464928549706061809033278654009835520 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (322608497919821065748480 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (30425474783785183534075140464332612380025989625998618264116825943484454601064834099283875616418310307421299904188566811106057667117381 : Int) * 322951963064948787649401 * (644071987959706562873588173401924755401295513254718689172204310942018234750797223623392525710892117922547016473649234464928549706061809033278654009835520 : Int) = (30425474783785183534075140464332612380025989625998618264116825943484454601064834099283875616418310307421299904188566811106057667117381 : Int) * 644757699217294887671048130931704618393634123891844354440353899856357404371913492776454007914033936917762293535414064510999282729440758105148147036750149 * (322608497919821065748480 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogP6) / ((1 : Rat) - (q11EdgeS005G006082F00LogY ^ 2))) = N3.frac (30425474783785183534075140464332612380025989625998618264116825943484454601064834099283875616418310307421299904188566811106057667117381) (644071987959706562873588173401924755401295513254718689172204310942018234750797223623392525710892117922547016473649234464928549706061809033278654009835520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (644071987959706562873588173401924755401295513254718689172204310942018234750797223623392525710892117922547016473649234464928549706061809033278654009835520 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (30425474783785183534075140464332612380025989625998618264116825943484454601064834099283875616418310307421299904188566811106057667117381 : Int) * (322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760 : Int) = (30425474783785183534075140464332612380025989625998618264116825943484454601064834099283875616418310307421299904188566811106057667117381 : Int) * 1 * 644071987959706562873588173401924755401295513254718689172204310942018234750797223623392525710892117922547016473649234464928549706061809033278654009835520 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogP6) / ((1 : Rat) - (q11EdgeS005G006082F00LogY ^ 2)))) = N3.frac (30425474783785183534075140464332612380025989625998618264116825943484454601064834099283875616418310307421299904188566811106057667117381) (322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G006082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G006082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G006082F00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G006082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1173642878421 : Int) * 274877906944 - (293410719605 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G006082F00LogUp - q11EdgeS005G006082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1173642878420 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (293410719605 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1173642878420 : Int) = (1 : Int) * 1099511627776 * (293410719605 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G006082F00LogUp - q11EdgeS005G006082F00LogDown) / q11EdgeS005G006082F00LogDown) = N3.frac (1) (1173642878420) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (64407198795970656287358817340192475540129551325471868917220431094201823475079722362339252571089211792254701647364923446492854970606180903327865400983552 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((217101965693765624153810331074661317993419112289568499390961550175259232912891803851172030337107312422839921451668602557089495304 : Int) * 322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760 - (30425474783785183534075140464332612380025989625998618264116825943484454601064834099283875616418310307421299904188566811106057667117381 : Int) * 3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915) * (64407198795970656287358817340192475540129551325471868917220431094201823475079722362339252571089211792254701647364923446492854970606180903327865400983552 : Int) = (4202336342874375098258330280228130462323223127568568914974202700014644502924979337797667617444433730814669712510535583883963011989128433824875918884799 : Int) * 3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915 * 322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogP6) / ((1 : Rat) - (q11EdgeS005G006082F00LogY ^ 2))))) = N3.frac (4202336342874375098258330280228130462323223127568568914974202700014644502924979337797667617444433730814669712510535583883963011989128433824875918884799) (64407198795970656287358817340192475540129551325471868917220431094201823475079722362339252571089211792254701647364923446492854970606180903327865400983552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G006082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (64407198795970656287358817340192475540129551325471868917220431094201823475079722362339252571089211792254701647364923446492854970606180903327865400983552 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (30711745641694381850890549345108258981766486799941954096422400996304427850284444028062464032692533393981314490969144557234218106558886005081112576000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((4202336342874375098258330280228130462323223127568568914974202700014644502924979337797667617444433730814669712510535583883963011989128433824875918884799 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 64407198795970656287358817340192475540129551325471868917220431094201823475079722362339252571089211792254701647364923446492854970606180903327865400983552) * (30711745641694381850890549345108258981766486799941954096422400996304427850284444028062464032692533393981314490969144557234218106558886005081112576000000000000000000000 : Int) = (44579349922779228378251283660203237295416495863297861465449166026801957695683257503448824175456009403681267386047671268273502827623540039653572925110164596686576653259 : Int) * 64407198795970656287358817340192475540129551325471868917220431094201823475079722362339252571089211792254701647364923446492854970606180903327865400983552 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogP6) / ((1 : Rat) - (q11EdgeS005G006082F00LogY ^ 2))))) + ((q11EdgeS005G006082F00LogK : Rat) * L2.lo)) = N3.frac (44579349922779228378251283660203237295416495863297861465449166026801957695683257503448824175456009403681267386047671268273502827623540039653572925110164596686576653259) (30711745641694381850890549345108258981766486799941954096422400996304427850284444028062464032692533393981314490969144557234218106558886005081112576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((217101965693765624153810331074661317993419112289568499390961550175259232912891803851172030337107312422839921451668602557089495304 : Int) * 322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760 + (30425474783785183534075140464332612380025989625998618264116825943484454601064834099283875616418310307421299904188566811106057667117381 : Int) * 3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915) * (322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760 : Int) = (21011681714371875552142600968711019379766396566508069334922992752070459042858548575957247289351836852641099795389298534262414868322775791336494928658757 : Int) * 3327417970040474356743432595316027621205315685498618688079299627343727675964851629400168972063578289964664894922957044595907715915 * 322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogP6) / ((1 : Rat) - (q11EdgeS005G006082F00LogY ^ 2))))) = N3.frac (21011681714371875552142600968711019379766396566508069334922992752070459042858548575957247289351836852641099795389298534262414868322775791336494928658757) (322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1173642878420 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (64407198795970656287358817340192475540129551325471868917220431094201823475079722362339252571089211792254701647364923446492854970606180903327865400983552 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((21011681714371875552142600968711019379766396566508069334922992752070459042858548575957247289351836852641099795389298534262414868322775791336494928658757 : Int) * 1173642878420 + (1 : Int) * 322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760) * (64407198795970656287358817340192475540129551325471868917220431094201823475079722362339252571089211792254701647364923446492854970606180903327865400983552 : Int) = (4202336342929253131656474927150996247382384240345618373751596523093035873675170698432406090166428955802666063608293655214569541137779749020408683200577 : Int) * 322035993979853281436794086700962377700647756627359344586102155471009117375398611811696262855446058961273508236824617232464274853030904516639327004917760 * 1173642878420 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogP6) / ((1 : Rat) - (q11EdgeS005G006082F00LogY ^ 2))))) + ((q11EdgeS005G006082F00LogUp - q11EdgeS005G006082F00LogDown) / q11EdgeS005G006082F00LogDown)) = N3.frac (4202336342929253131656474927150996247382384240345618373751596523093035873675170698432406090166428955802666063608293655214569541137779749020408683200577) (64407198795970656287358817340192475540129551325471868917220431094201823475079722362339252571089211792254701647364923446492854970606180903327865400983552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G006082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (64407198795970656287358817340192475540129551325471868917220431094201823475079722362339252571089211792254701647364923446492854970606180903327865400983552 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (30711745641694381850890549345108258981766486799941954096422400996304427850284444028062464032692533393981314490969144557234218106558886005081112576000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((4202336342929253131656474927150996247382384240345618373751596523093035873675170698432406090166428955802666063608293655214569541137779749020408683200577 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 64407198795970656287358817340192475540129551325471868917220431094201823475079722362339252571089211792254701647364923446492854970606180903327865400983552) * (30711745641694381850890549345108258981766486799941954096422400996304427850284444028062464032692533393981314490969144557234218106558886005081112576000000000000000000000 : Int) = (44579349922805396263806054627932236956687533321458945835994387796959454676629146128986287420691526271181894358360568232783045260619994832672161217354594357527305284661 : Int) * 64407198795970656287358817340192475540129551325471868917220431094201823475079722362339252571089211792254701647364923446492854970606180903327865400983552 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogP6) / ((1 : Rat) - (q11EdgeS005G006082F00LogY ^ 2))))) + ((q11EdgeS005G006082F00LogUp - q11EdgeS005G006082F00LogDown) / q11EdgeS005G006082F00LogDown)) + ((q11EdgeS005G006082F00LogK : Rat) * L2.hi)) = N3.frac (44579349922805396263806054627932236956687533321458945835994387796959454676629146128986287420691526271181894358360568232783045260619994832672161217354594357527305284661) (30711745641694381850890549345108258981766486799941954096422400996304427850284444028062464032692533393981314490969144557234218106558886005081112576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (30711745641694381850890549345108258981766486799941954096422400996304427850284444028062464032692533393981314490969144557234218106558886005081112576000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1595985919219 : Int) * 30711745641694381850890549345108258981766486799941954096422400996304427850284444028062464032692533393981314490969144557234218106558886005081112576000000000000000000000 ≤ (44579349922779228378251283660203237295416495863297861465449166026801957695683257503448824175456009403681267386047671268273502827623540039653572925110164596686576653259 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (44579349922779228378251283660203237295416495863297861465449166026801957695683257503448824175456009403681267386047671268273502827623540039653572925110164596686576653259 : Int) * 1099511627776 < ((1595985919219 : Int)+1) * 30711745641694381850890549345108258981766486799941954096422400996304427850284444028062464032692533393981314490969144557234218106558886005081112576000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogP6) / ((1 : Rat) - (q11EdgeS005G006082F00LogY ^ 2))))) + ((q11EdgeS005G006082F00LogK : Rat) * L2.lo))) = N3.frac (1595985919219) 1099511627776 := root129_rdn_cert (1595985919219 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (30711745641694381850890549345108258981766486799941954096422400996304427850284444028062464032692533393981314490969144557234218106558886005081112576000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1595985919221 : Int)-1) * 30711745641694381850890549345108258981766486799941954096422400996304427850284444028062464032692533393981314490969144557234218106558886005081112576000000000000000000000 < (44579349922805396263806054627932236956687533321458945835994387796959454676629146128986287420691526271181894358360568232783045260619994832672161217354594357527305284661 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (44579349922805396263806054627932236956687533321458945835994387796959454676629146128986287420691526271181894358360568232783045260619994832672161217354594357527305284661 : Int) * 1099511627776 ≤ (1595985919221 : Int) * 30711745641694381850890549345108258981766486799941954096422400996304427850284444028062464032692533393981314490969144557234218106558886005081112576000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogP6) / ((1 : Rat) - (q11EdgeS005G006082F00LogY ^ 2))))) + ((q11EdgeS005G006082F00LogUp - q11EdgeS005G006082F00LogDown) / q11EdgeS005G006082F00LogDown)) + ((q11EdgeS005G006082F00LogK : Rat) * L2.hi))) = N3.frac (1595985919221) 1099511627776 := root129_rup_cert (1595985919221 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G006082F00LogPositive.lo = N3.frac (1595985919219) (1099511627776) := by simp only [q11EdgeS005G006082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G006082F00LogPositive.hi = N3.frac (1595985919221) (1099511627776) := by simp only [q11EdgeS005G006082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1595985919219 : Int) * 1099511627776 = (1595985919219 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogP6) / ((1 : Rat) - (q11EdgeS005G006082F00LogY ^ 2))))) + ((q11EdgeS005G006082F00LogK : Rat) * L2.lo))) = q11EdgeS005G006082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1595985919221 : Int) * 1099511627776 = (1595985919221 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F00LogY * q11EdgeS005G006082F00LogP6) / ((1 : Rat) - (q11EdgeS005G006082F00LogY ^ 2))))) + ((q11EdgeS005G006082F00LogUp - q11EdgeS005G006082F00LogDown) / q11EdgeS005G006082F00LogDown)) + ((q11EdgeS005G006082F00LogK : Rat) * L2.hi))) = q11EdgeS005G006082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G006082F00LogValue : QI := ⟨((1595985919219 : Rat) / 1099511627776), ((1595985919221 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082F00LogValue_exact : logI q11EdgeS005G006082F00LogArgument = q11EdgeS005G006082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082F00LogArgument q11EdgeS005G006082F00LogK q11EdgeS005G006082F00LogPositive q11EdgeS005G006082F00LogValue q11EdgeS005G006082F00LogK_exact q11EdgeS005G006082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F00LogArgument = N3.frac (370458698563991780605655018956553828157820441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (86764818790134910858443924638745036025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 86764818790134910858443924638745036025000000 < (370458698563991780605655018956553828157820441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082F00LogPositive.lo = N3.frac (1595985919219) (1099511627776) := by simp only [q11EdgeS005G006082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082F00LogPositive.hi = N3.frac (1595985919221) (1099511627776) := by simp only [q11EdgeS005G006082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082F00LogValue.lo = N3.frac (1595985919219) (1099511627776) := by simp only [q11EdgeS005G006082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082F00LogValue.hi = N3.frac (1595985919221) (1099511627776) := by simp only [q11EdgeS005G006082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1595985919219 : Int) * 1099511627776 = (1595985919219 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082F00LogPositive.lo = q11EdgeS005G006082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1595985919221 : Int) * 1099511627776 = (1595985919221 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082F00LogPositive.hi = q11EdgeS005G006082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082F00AtanMagnitude : Rat := ((16041304267215334710021 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082F00AtanReduced : Rat := ((10636505815850000000000 : Rat) / 16041304267215334710021)
def q11EdgeS005G006082F00AtanRatio : Rat := ((-5577889538246004130063 : Rat) / 96074734516411338840084)
def q11EdgeS005G006082F00AtanDown : Rat := ((-31917623487 : Rat) / 549755813888)
def q11EdgeS005G006082F00AtanUp : Rat := ((-63835246973 : Rat) / 1099511627776)
def q11EdgeS005G006082F00AtanIndex : Nat := 3
theorem q11EdgeS005G006082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082F00AtanArgument = q11EdgeS005G006082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082F00AtanArgument = N3.frac (16041304267215334710021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 10636505815850000000000 ≤ (16041304267215334710021 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082F00AtanMagnitude = N3.frac (16041304267215334710021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16041304267215334710021 : Int) * 10636505815850000000000 = (16041304267215334710021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082F00AtanArgument = q11EdgeS005G006082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082F00AtanMagnitude = q11EdgeS005G006082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G006082F00AtanMagnitude = N3.frac (16041304267215334710021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 10636505815850000000000 < (16041304267215334710021 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G006082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (16041304267215334710021 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16041304267215334710021 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 10636505815850000000000 * (16041304267215334710021 : Int) = (10636505815850000000000 : Int) * 1 * (16041304267215334710021 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G006082F00AtanMagnitude) = N3.frac (10636505815850000000000) (16041304267215334710021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G006082F00AtanReduced = N3.frac (10636505815850000000000) (16041304267215334710021) := by simp only [q11EdgeS005G006082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (16041304267215334710021 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (16041304267215334710021 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (10636505815850000000000 : Int) * 16041304267215334710021 = (10636505815850000000000 : Int) * 16041304267215334710021 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G006082F00AtanMagnitude) = q11EdgeS005G006082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G006082F00AtanIndex_exact : atIdx q11EdgeS005G006082F00AtanReduced = q11EdgeS005G006082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G006082F00AtanReduced = N3.frac (10636505815850000000000) (16041304267215334710021) := by simp only [q11EdgeS005G006082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (16041304267215334710021 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 16041304267215334710021 ≤ (10636505815850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (16041304267215334710021 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 16041304267215334710021 ≤ (10636505815850000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (16041304267215334710021 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 16041304267215334710021 ≤ (10636505815850000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G006082F00AtanIndex]
theorem q11EdgeS005G006082F00AtanRatio_exact : (q11EdgeS005G006082F00AtanReduced - (q11EdgeS005G006082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082F00AtanReduced * ((q11EdgeS005G006082F00AtanIndex : Rat) / 4)) = q11EdgeS005G006082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G006082F00AtanReduced = N3.frac (10636505815850000000000) (16041304267215334710021) := by simp only [q11EdgeS005G006082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G006082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G006082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G006082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (16041304267215334710021 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (64165217068861338840084 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((10636505815850000000000 : Int) * 4 - (3 : Int) * 16041304267215334710021) * (64165217068861338840084 : Int) = (-5577889538246004130063 : Int) * 16041304267215334710021 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082F00AtanReduced - ((q11EdgeS005G006082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5577889538246004130063) (64165217068861338840084) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (16041304267215334710021 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5347101422405111570007 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10636505815850000000000 : Int) * (3 : Int) * (5347101422405111570007 : Int) = (2659126453962500000000 : Int) * 16041304267215334710021 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082F00AtanReduced * ((q11EdgeS005G006082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2659126453962500000000) (5347101422405111570007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5347101422405111570007 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5347101422405111570007 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 5347101422405111570007 + (2659126453962500000000 : Int) * 1) * (5347101422405111570007 : Int) = (8006227876367611570007 : Int) * 1 * 5347101422405111570007 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082F00AtanReduced * ((q11EdgeS005G006082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8006227876367611570007) (5347101422405111570007) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (64165217068861338840084 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5347101422405111570007 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (96074734516411338840084 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8006227876367611570007 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-5577889538246004130063 : Int) * 5347101422405111570007 * (96074734516411338840084 : Int) = (-5577889538246004130063 : Int) * 64165217068861338840084 * (8006227876367611570007 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082F00AtanReduced - ((q11EdgeS005G006082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082F00AtanReduced * ((q11EdgeS005G006082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5577889538246004130063) (96074734516411338840084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082F00AtanRatio = N3.frac (-5577889538246004130063) (96074734516411338840084) := by simp only [q11EdgeS005G006082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (96074734516411338840084 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (96074734516411338840084 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-5577889538246004130063 : Int) * 96074734516411338840084 = (-5577889538246004130063 : Int) * 96074734516411338840084 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082F00AtanReduced - ((q11EdgeS005G006082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082F00AtanReduced * ((q11EdgeS005G006082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082F00AtanDown_exact : rdn q11EdgeS005G006082F00AtanRatio = q11EdgeS005G006082F00AtanDown := by
  have hBridge1 : q11EdgeS005G006082F00AtanRatio = N3.frac (-5577889538246004130063) (96074734516411338840084) := by simp only [q11EdgeS005G006082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (96074734516411338840084 : Nat) := by decide +kernel
  have hInt3 : (-63835246974 : Int) * 96074734516411338840084 ≤ (-5577889538246004130063 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5577889538246004130063 : Int) * 1099511627776 < ((-63835246974 : Int)+1) * 96074734516411338840084 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082F00AtanRatio) = N3.frac (-63835246974) 1099511627776 := root129_rdn_cert (-63835246974 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-63835246974 : Int) * 549755813888 = (-31917623487 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082F00AtanRatio) = q11EdgeS005G006082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082F00AtanUp_exact : rup q11EdgeS005G006082F00AtanRatio = q11EdgeS005G006082F00AtanUp := by
  have hBridge1 : q11EdgeS005G006082F00AtanRatio = N3.frac (-5577889538246004130063) (96074734516411338840084) := by simp only [q11EdgeS005G006082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (96074734516411338840084 : Nat) := by decide +kernel
  have hInt3 : ((-63835246973 : Int)-1) * 96074734516411338840084 < (-5577889538246004130063 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5577889538246004130063 : Int) * 1099511627776 ≤ (-63835246973 : Int) * 96074734516411338840084 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082F00AtanRatio) = N3.frac (-63835246973) 1099511627776 := root129_rup_cert (-63835246973 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082F00AtanUp = N3.frac (-63835246973) (1099511627776) := by simp only [q11EdgeS005G006082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-63835246973 : Int) * 1099511627776 = (-63835246973 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082F00AtanRatio) = q11EdgeS005G006082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082F00AtanH0 : Rat := ((969776798132415638085778134014752136530661909625246540908110184859492591258552323720017684062054631150311150273416496733 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G006082F00AtanH1 : Rat := ((3205843165361565404147270327028851666158546034660964798571360256961033990527758723385490740284009 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G006082F00AtanH2 : Rat := ((2120633222263642248506746654905999189411425020924634925942343389942406493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G006082F00AtanH3 : Rat := ((1002155439032331585197317197484889656367047486215 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G006082F00AtanH4 : Rat := ((3315377391738709184089463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G006082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082F00AtanP1 : Rat := ((1018734689057894039169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G006082F00AtanP2 : Rat := ((1037820366689884052978921786653301706210561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G006082F00AtanP3 : Rat := ((1057263608557768603117071500120805833547478939253057749095463809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G006082F00AtanP4 : Rat := ((1077071113516325397196236004374430746188944245073255118254126451701522157078467934721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G006082F00AtanP5 : Rat := ((1097249705921293447169221545753216715787453399704982970711303900831357819208629090533292429988248109086849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G006082F00AtanP6 : Rat := ((1117806337980594555832455935846560446048408183401992886219158785348758357225014103909505300960259490105700016242125220828788481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G006082F00AtanH6_exact : hsum (-q11EdgeS005G006082F00AtanDown ^ 2) 6 0 = q11EdgeS005G006082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge8 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (-1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082F00AtanH5_exact : hsum (-q11EdgeS005G006082F00AtanDown ^ 2) 5 1 = q11EdgeS005G006082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge8 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (-1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1018734689057894039169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH6)) = q11EdgeS005G006082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F00AtanDown ^ 2) 5 0 q11EdgeS005G006082F00AtanH6 q11EdgeS005G006082F00AtanH5 q11EdgeS005G006082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4fce8af0fe58ebf3 : q11EdgeS005G006082F00AtanH4 = N3.frac (3315377391738709184089463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanH4_exact : hsum (-q11EdgeS005G006082F00AtanDown ^ 2) 4 2 = q11EdgeS005G006082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge8 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (-1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F00AtanH4 = N3.frac (3315377391738709184089463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4fce8af0fe58ebf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1018734689057894039169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1018734689057894039169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH5) = N3.frac (-1018734689057894039169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1018734689057894039169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315377391738709184089463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH5)) = N3.frac (3315377391738709184089463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315377391738709184089463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315377391738709184089463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH5)) = q11EdgeS005G006082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F00AtanDown ^ 2) 4 1 q11EdgeS005G006082F00AtanH5 q11EdgeS005G006082F00AtanH4 q11EdgeS005G006082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ad32a6967c4fcf80 : q11EdgeS005G006082F00AtanH3 = N3.frac (1002155439032331585197317197484889656367047486215) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanH3_exact : hsum (-q11EdgeS005G006082F00AtanDown ^ 2) 3 3 = q11EdgeS005G006082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge8 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (-1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F00AtanH3 = N3.frac (1002155439032331585197317197484889656367047486215) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ad32a6967c4fcf80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F00AtanH4 = N3.frac (3315377391738709184089463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4fce8af0fe58ebf3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1018734689057894039169 : Int) * (3315377391738709184089463 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-375276661809167295388017858222131378058019583 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH4) = N3.frac (-375276661809167295388017858222131378058019583) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-375276661809167295388017858222131378058019583 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002155439032331585197317197484889656367047486215 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH4)) = N3.frac (1002155439032331585197317197484889656367047486215) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002155439032331585197317197484889656367047486215 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002155439032331585197317197484889656367047486215 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH4)) = q11EdgeS005G006082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F00AtanDown ^ 2) 3 2 q11EdgeS005G006082F00AtanH4 q11EdgeS005G006082F00AtanH3 q11EdgeS005G006082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e166e56917e94507 : q11EdgeS005G006082F00AtanH2 = N3.frac (2120633222263642248506746654905999189411425020924634925942343389942406493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanH2_exact : hsum (-q11EdgeS005G006082F00AtanDown ^ 2) 2 4 = q11EdgeS005G006082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge8 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (-1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F00AtanH2 = N3.frac (2120633222263642248506746654905999189411425020924634925942343389942406493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e166e56917e94507
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F00AtanH3 = N3.frac (1002155439032331585197317197484889656367047486215) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ad32a6967c4fcf80
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1018734689057894039169 : Int) * (1002155439032331585197317197484889656367047486215 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1020930509570279604631630135064929988703308500768826609542814197555335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH3) = N3.frac (-1020930509570279604631630135064929988703308500768826609542814197555335) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1020930509570279604631630135064929988703308500768826609542814197555335 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120633222263642248506746654905999189411425020924634925942343389942406493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH3)) = N3.frac (2120633222263642248506746654905999189411425020924634925942343389942406493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120633222263642248506746654905999189411425020924634925942343389942406493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120633222263642248506746654905999189411425020924634925942343389942406493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH3)) = q11EdgeS005G006082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F00AtanDown ^ 2) 2 3 q11EdgeS005G006082F00AtanH3 q11EdgeS005G006082F00AtanH2 q11EdgeS005G006082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6d2e3e878c2befb5 : q11EdgeS005G006082F00AtanH1 = N3.frac (3205843165361565404147270327028851666158546034660964798571360256961033990527758723385490740284009) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanH1_exact : hsum (-q11EdgeS005G006082F00AtanDown ^ 2) 1 5 = q11EdgeS005G006082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge8 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (-1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F00AtanH1 = N3.frac (3205843165361565404147270327028851666158546034660964798571360256961033990527758723385490740284009) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d2e3e878c2befb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F00AtanH2 = N3.frac (2120633222263642248506746654905999189411425020924634925942343389942406493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e166e56917e94507
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1018734689057894039169 : Int) * (2120633222263642248506746654905999189411425020924634925942343389942406493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2160362626288591484872595255067106231059187804823343743935928684283714649010909599159861924317 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH2) = N3.frac (-2160362626288591484872595255067106231059187804823343743935928684283714649010909599159861924317) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2160362626288591484872595255067106231059187804823343743935928684283714649010909599159861924317 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3205843165361565404147270327028851666158546034660964798571360256961033990527758723385490740284009 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH2)) = N3.frac (3205843165361565404147270327028851666158546034660964798571360256961033990527758723385490740284009) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3205843165361565404147270327028851666158546034660964798571360256961033990527758723385490740284009 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3205843165361565404147270327028851666158546034660964798571360256961033990527758723385490740284009 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH2)) = q11EdgeS005G006082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F00AtanDown ^ 2) 1 4 q11EdgeS005G006082F00AtanH2 q11EdgeS005G006082F00AtanH1 q11EdgeS005G006082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ac20a113f7d3d8cf : q11EdgeS005G006082F00AtanH0 = N3.frac (969776798132415638085778134014752136530661909625246540908110184859492591258552323720017684062054631150311150273416496733) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanH0_exact : hsum (-q11EdgeS005G006082F00AtanDown ^ 2) 0 6 = q11EdgeS005G006082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge8 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (-1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F00AtanH0 = N3.frac (969776798132415638085778134014752136530661909625246540908110184859492591258552323720017684062054631150311150273416496733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac20a113f7d3d8cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F00AtanH1 = N3.frac (3205843165361565404147270327028851666158546034660964798571360256961033990527758723385490740284009) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d2e3e878c2befb5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1018734689057894039169 : Int) * (3205843165361565404147270327028851666158546034660964798571360256961033990527758723385490740284009 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1088634546744329704777414052786507626502865999022064990135764621121993191138945745229836458309690239164163407743449507 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH1) = N3.frac (-1088634546744329704777414052786507626502865999022064990135764621121993191138945745229836458309690239164163407743449507) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1088634546744329704777414052786507626502865999022064990135764621121993191138945745229836458309690239164163407743449507 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969776798132415638085778134014752136530661909625246540908110184859492591258552323720017684062054631150311150273416496733 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH1)) = N3.frac (969776798132415638085778134014752136530661909625246540908110184859492591258552323720017684062054631150311150273416496733) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969776798132415638085778134014752136530661909625246540908110184859492591258552323720017684062054631150311150273416496733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969776798132415638085778134014752136530661909625246540908110184859492591258552323720017684062054631150311150273416496733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082F00AtanDown ^ 2)) * q11EdgeS005G006082F00AtanH1)) = q11EdgeS005G006082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F00AtanDown ^ 2) 0 5 q11EdgeS005G006082F00AtanH1 q11EdgeS005G006082F00AtanH0 q11EdgeS005G006082F00AtanH1_exact hBridge33
theorem q11EdgeS005G006082F00AtanP0_exact : (q11EdgeS005G006082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G006082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_368801f07033814e : q11EdgeS005G006082F00AtanP1 = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanP1_exact : (q11EdgeS005G006082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G006082F00AtanP1 = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_368801f07033814e
  have hBridge2 : q11EdgeS005G006082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge10 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1018734689057894039169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F00AtanP0 * (q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1018734689057894039169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1018734689057894039169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F00AtanP0 * (q11EdgeS005G006082F00AtanDown ^ 2)) = q11EdgeS005G006082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F00AtanDown ^ 2) 0 q11EdgeS005G006082F00AtanP0 q11EdgeS005G006082F00AtanP1 q11EdgeS005G006082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_69ddc2dab5b70cb9 : q11EdgeS005G006082F00AtanP2 = N3.frac (1037820366689884052978921786653301706210561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanP2_exact : (q11EdgeS005G006082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G006082F00AtanP2 = N3.frac (1037820366689884052978921786653301706210561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_69ddc2dab5b70cb9
  have hBridge2 : q11EdgeS005G006082F00AtanP1 = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_368801f07033814e
  have hBridge3 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge10 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1018734689057894039169 : Int) * (1018734689057894039169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1037820366689884052978921786653301706210561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F00AtanP1 * (q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (1037820366689884052978921786653301706210561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1037820366689884052978921786653301706210561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1037820366689884052978921786653301706210561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F00AtanP1 * (q11EdgeS005G006082F00AtanDown ^ 2)) = q11EdgeS005G006082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F00AtanDown ^ 2) 1 q11EdgeS005G006082F00AtanP1 q11EdgeS005G006082F00AtanP2 q11EdgeS005G006082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eb272cb9ccb12ae2 : q11EdgeS005G006082F00AtanP3 = N3.frac (1057263608557768603117071500120805833547478939253057749095463809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanP3_exact : (q11EdgeS005G006082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G006082F00AtanP3 = N3.frac (1057263608557768603117071500120805833547478939253057749095463809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eb272cb9ccb12ae2
  have hBridge2 : q11EdgeS005G006082F00AtanP2 = N3.frac (1037820366689884052978921786653301706210561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_69ddc2dab5b70cb9
  have hBridge3 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge10 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1037820366689884052978921786653301706210561 : Int) * (1018734689057894039169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1057263608557768603117071500120805833547478939253057749095463809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F00AtanP2 * (q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (1057263608557768603117071500120805833547478939253057749095463809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1057263608557768603117071500120805833547478939253057749095463809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1057263608557768603117071500120805833547478939253057749095463809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F00AtanP2 * (q11EdgeS005G006082F00AtanDown ^ 2)) = q11EdgeS005G006082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F00AtanDown ^ 2) 2 q11EdgeS005G006082F00AtanP2 q11EdgeS005G006082F00AtanP3 q11EdgeS005G006082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_33390e56fcb6fc67 : q11EdgeS005G006082F00AtanP4 = N3.frac (1077071113516325397196236004374430746188944245073255118254126451701522157078467934721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanP4_exact : (q11EdgeS005G006082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G006082F00AtanP4 = N3.frac (1077071113516325397196236004374430746188944245073255118254126451701522157078467934721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33390e56fcb6fc67
  have hBridge2 : q11EdgeS005G006082F00AtanP3 = N3.frac (1057263608557768603117071500120805833547478939253057749095463809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eb272cb9ccb12ae2
  have hBridge3 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge10 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1057263608557768603117071500120805833547478939253057749095463809 : Int) * (1018734689057894039169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1077071113516325397196236004374430746188944245073255118254126451701522157078467934721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F00AtanP3 * (q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (1077071113516325397196236004374430746188944245073255118254126451701522157078467934721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1077071113516325397196236004374430746188944245073255118254126451701522157078467934721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1077071113516325397196236004374430746188944245073255118254126451701522157078467934721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F00AtanP3 * (q11EdgeS005G006082F00AtanDown ^ 2)) = q11EdgeS005G006082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F00AtanDown ^ 2) 3 q11EdgeS005G006082F00AtanP3 q11EdgeS005G006082F00AtanP4 q11EdgeS005G006082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8ddf219764fc31bd : q11EdgeS005G006082F00AtanP5 = N3.frac (1097249705921293447169221545753216715787453399704982970711303900831357819208629090533292429988248109086849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanP5_exact : (q11EdgeS005G006082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G006082F00AtanP5 = N3.frac (1097249705921293447169221545753216715787453399704982970711303900831357819208629090533292429988248109086849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8ddf219764fc31bd
  have hBridge2 : q11EdgeS005G006082F00AtanP4 = N3.frac (1077071113516325397196236004374430746188944245073255118254126451701522157078467934721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33390e56fcb6fc67
  have hBridge3 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge10 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1077071113516325397196236004374430746188944245073255118254126451701522157078467934721 : Int) * (1018734689057894039169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1097249705921293447169221545753216715787453399704982970711303900831357819208629090533292429988248109086849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F00AtanP4 * (q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (1097249705921293447169221545753216715787453399704982970711303900831357819208629090533292429988248109086849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1097249705921293447169221545753216715787453399704982970711303900831357819208629090533292429988248109086849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1097249705921293447169221545753216715787453399704982970711303900831357819208629090533292429988248109086849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F00AtanP4 * (q11EdgeS005G006082F00AtanDown ^ 2)) = q11EdgeS005G006082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F00AtanDown ^ 2) 4 q11EdgeS005G006082F00AtanP4 q11EdgeS005G006082F00AtanP5 q11EdgeS005G006082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d1f6df4d3140e15f : q11EdgeS005G006082F00AtanP6 = N3.frac (1117806337980594555832455935846560446048408183401992886219158785348758357225014103909505300960259490105700016242125220828788481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanP6_exact : (q11EdgeS005G006082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G006082F00AtanP6 = N3.frac (1117806337980594555832455935846560446048408183401992886219158785348758357225014103909505300960259490105700016242125220828788481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d1f6df4d3140e15f
  have hBridge2 : q11EdgeS005G006082F00AtanP5 = N3.frac (1097249705921293447169221545753216715787453399704982970711303900831357819208629090533292429988248109086849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8ddf219764fc31bd
  have hBridge3 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31917623487 : Int) * (-31917623487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1018734689057894039169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F00AtanDown ^ 2) = (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanDown) := pow_two q11EdgeS005G006082F00AtanDown
  have hBridge10 : (q11EdgeS005G006082F00AtanDown ^ 2) = N3.frac (1018734689057894039169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1097249705921293447169221545753216715787453399704982970711303900831357819208629090533292429988248109086849 : Int) * (1018734689057894039169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1117806337980594555832455935846560446048408183401992886219158785348758357225014103909505300960259490105700016242125220828788481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F00AtanP5 * (q11EdgeS005G006082F00AtanDown ^ 2)) = N3.frac (1117806337980594555832455935846560446048408183401992886219158785348758357225014103909505300960259490105700016242125220828788481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1117806337980594555832455935846560446048408183401992886219158785348758357225014103909505300960259490105700016242125220828788481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1117806337980594555832455935846560446048408183401992886219158785348758357225014103909505300960259490105700016242125220828788481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F00AtanP5 * (q11EdgeS005G006082F00AtanDown ^ 2)) = q11EdgeS005G006082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F00AtanDown ^ 2) 5 q11EdgeS005G006082F00AtanP5 q11EdgeS005G006082F00AtanP6 q11EdgeS005G006082F00AtanP5_exact hBridge19
def q11EdgeS005G006082F00AtanSeries : QI := ⟨((-121614497823487528132856156855090786303215957844981918296277858166062853030538490372333815027320750694826707683335806248617732427219834104920619786384339007 : Rat) / (5005 * 2 ^ 507)), ((-121614497821580231191487456826100597274870197858907323539009717340934784050564026216807050972806759943396250543930791979175650228156448191480574138052874177 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G006082F00AtanShifted : QI := ⟨((117096817830272578809987531650320637271253199023571352424161192598089688718697922471018354326985601072945769129556073186150087994477048652515453406080396564970982610426353 : Rat) / (477313995361328125 * 2 ^ 507)), ((117096817830454472820861875998086824305473990824399354197818439224514964331215187784890107181317827011577864017418534420116841595969250075905974511995944970447141170980367 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G006082F00AtanPositive : QI := ⟨((197049408548404263751037112552604886536125304069425604540893886169807642469250058154354222621469273567397244842144360198077456573786230818830133506377196090526775383546353 : Rat) / (477313995361328125 * 2 ^ 507)), ((197049408548586157762911415396008292201902249094900953345608523753291361640810528625533174551180246829466276180940119180246125937855241211666524507862334119552244813276687 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G006082F00AtanValue : QI := ⟨((541667771439 : Rat) / 549755813888), ((33854235715 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_b3484364860058df : q11EdgeS005G006082F00AtanSeries.lo = N3.frac (-121614497823487528132856156855090786303215957844981918296277858166062853030538490372333815027320750694826707683335806248617732427219834104920619786384339007) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3de1e3e6f54f64d : q11EdgeS005G006082F00AtanSeries.hi = N3.frac (-121614497821580231191487456826100597274870197858907323539009717340934784050564026216807050972806759943396250543930791979175650228156448191480574138052874177) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanSeries_exact : atser q11EdgeS005G006082F00AtanRatio = q11EdgeS005G006082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082F00AtanRatio q11EdgeS005G006082F00AtanDown q11EdgeS005G006082F00AtanUp q11EdgeS005G006082F00AtanH0 q11EdgeS005G006082F00AtanP6 q11EdgeS005G006082F00AtanSeries
    q11EdgeS005G006082F00AtanDown_exact q11EdgeS005G006082F00AtanUp_exact q11EdgeS005G006082F00AtanH0_exact q11EdgeS005G006082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F00AtanDown = N3.frac (-31917623487) (549755813888) := by simp only [q11EdgeS005G006082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082F00AtanUp = N3.frac (-63835246973) (1099511627776) := by simp only [q11EdgeS005G006082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082F00AtanH0 = N3.frac (969776798132415638085778134014752136530661909625246540908110184859492591258552323720017684062054631150311150273416496733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac20a113f7d3d8cf
  have hBridge7 : q11EdgeS005G006082F00AtanP6 = N3.frac (1117806337980594555832455935846560446048408183401992886219158785348758357225014103909505300960259490105700016242125220828788481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d1f6df4d3140e15f
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-31917623487 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-31917623487 : Int) * (969776798132415638085778134014752136530661909625246540908110184859492591258552323720017684062054631150311150273416496733 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-30952970709218847106212723890900286397414485262311040362254203945055252525656460537184463644874380460680292997324784847858459567971 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanH0) = N3.frac (-30952970709218847106212723890900286397414485262311040362254203945055252525656460537184463644874380460680292997324784847858459567971) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G006082F00AtanDown) = N3.frac (31917623487) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31917623487) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31917623487 : Int) * (1117806337980594555832455935846560446048408183401992886219158785348758357225014103909505300960259490105700016242125220828788481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (35677721827046884945462328414868742920959869373514451707795541076629921228852646306848284916480181955012334950985937427120000826920653247 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G006082F00AtanDown) * q11EdgeS005G006082F00AtanP6) = N3.frac (35677721827046884945462328414868742920959869373514451707795541076629921228852646306848284916480181955012334950985937427120000826920653247) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (35677721827046884945462328414868742920959869373514451707795541076629921228852646306848284916480181955012334950985937427120000826920653247 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (35677721827046884945462328414868742920959869373514451707795541076629921228852646306848284916480181955012334950985937427120000826920653247 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G006082F00AtanDown) * q11EdgeS005G006082F00AtanP6) / (13 : Rat)) = N3.frac (35677721827046884945462328414868742920959869373514451707795541076629921228852646306848284916480181955012334950985937427120000826920653247) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-30952970709218847106212723890900286397414485262311040362254203945055252525656460537184463644874380460680292997324784847858459567971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (35677721827046884945462328414868742920959869373514451707795541076629921228852646306848284916480181955012334950985937427120000826920653247 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-121614497823487528132856156855090786303215957844981918296277858166062853030538490372333815027320750694826707683335806248617732427219834104920619786384339007 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanH0) - (((-q11EdgeS005G006082F00AtanDown) * q11EdgeS005G006082F00AtanP6) / (13 : Rat))) = N3.frac (-121614497823487528132856156855090786303215957844981918296277858166062853030538490372333815027320750694826707683335806248617732427219834104920619786384339007) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-30952970709218847106212723890900286397414485262311040362254203945055252525656460537184463644874380460680292997324784847858459567971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (35677721827046884945462328414868742920959869373514451707795541076629921228852646306848284916480181955012334950985937427120000826920653247 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-121614497823487500661010350028989378297223078396049869157178440559935038027971861367294468810783094421647321993595700889119820168048015222519983057481338817 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanH0) + (((-q11EdgeS005G006082F00AtanDown) * q11EdgeS005G006082F00AtanP6) / (13 : Rat))) = N3.frac (-121614497823487500661010350028989378297223078396049869157178440559935038027971861367294468810783094421647321993595700889119820168048015222519983057481338817) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-63835246973 : Int) * 549755813888 - (-31917623487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G006082F00AtanUp - q11EdgeS005G006082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-121614497823487500661010350028989378297223078396049869157178440559935038027971861367294468810783094421647321993595700889119820168048015222519983057481338817 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-121614497821580231191487456826100597274870197858907323539009717340934784050564026216807050972806759943396250543930791979175650228156448191480574138052874177 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanH0) + (((-q11EdgeS005G006082F00AtanDown) * q11EdgeS005G006082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G006082F00AtanUp - q11EdgeS005G006082F00AtanDown)) = N3.frac (-121614497821580231191487456826100597274870197858907323539009717340934784050564026216807050972806759943396250543930791979175650228156448191480574138052874177) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G006082F00AtanSeries.lo = N3.frac (-121614497823487528132856156855090786303215957844981918296277858166062853030538490372333815027320750694826707683335806248617732427219834104920619786384339007) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3484364860058df
  have hBridge53 : q11EdgeS005G006082F00AtanSeries.hi = N3.frac (-121614497821580231191487456826100597274870197858907323539009717340934784050564026216807050972806759943396250543930791979175650228156448191480574138052874177) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3de1e3e6f54f64d
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-121614497823487528132856156855090786303215957844981918296277858166062853030538490372333815027320750694826707683335806248617732427219834104920619786384339007 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-121614497823487528132856156855090786303215957844981918296277858166062853030538490372333815027320750694826707683335806248617732427219834104920619786384339007 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanH0) - (((-q11EdgeS005G006082F00AtanDown) * q11EdgeS005G006082F00AtanP6) / (13 : Rat))) = q11EdgeS005G006082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-121614497821580231191487456826100597274870197858907323539009717340934784050564026216807050972806759943396250543930791979175650228156448191480574138052874177 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-121614497821580231191487456826100597274870197858907323539009717340934784050564026216807050972806759943396250543930791979175650228156448191480574138052874177 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G006082F00AtanDown * q11EdgeS005G006082F00AtanH0) + (((-q11EdgeS005G006082F00AtanDown) * q11EdgeS005G006082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G006082F00AtanUp - q11EdgeS005G006082F00AtanDown)) = q11EdgeS005G006082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0c5703f4a1174e41 : q11EdgeS005G006082F00AtanShifted.lo = N3.frac (117096817830272578809987531650320637271253199023571352424161192598089688718697922471018354326985601072945769129556073186150087994477048652515453406080396564970982610426353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89230ffb84de32c9 : q11EdgeS005G006082F00AtanShifted.hi = N3.frac (117096817830454472820861875998086824305473990824399354197818439224514964331215187784890107181317827011577864017418534420116841595969250075905974511995944970447141170980367) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanShifted_exact : atanS q11EdgeS005G006082F00AtanReduced = q11EdgeS005G006082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082F00AtanReduced q11EdgeS005G006082F00AtanRatio q11EdgeS005G006082F00AtanIndex q11EdgeS005G006082F00AtanSeries q11EdgeS005G006082F00AtanShifted
    q11EdgeS005G006082F00AtanIndex_exact q11EdgeS005G006082F00AtanRatio_exact q11EdgeS005G006082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082F00AtanSeries.lo = N3.frac (-121614497823487528132856156855090786303215957844981918296277858166062853030538490372333815027320750694826707683335806248617732427219834104920619786384339007) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3484364860058df
  have hBridge9 : q11EdgeS005G006082F00AtanSeries.hi = N3.frac (-121614497821580231191487456826100597274870197858907323539009717340934784050564026216807050972806759943396250543930791979175650228156448191480574138052874177) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3de1e3e6f54f64d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-121614497823487528132856156855090786303215957844981918296277858166062853030538490372333815027320750694826707683335806248617732427219834104920619786384339007 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (117096817830272578809987531650320637271253199023571352424161192598089688718697922471018354326985601072945769129556073186150087994477048652515453406080396564970982610426353 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G006082F00AtanSeries.lo) = N3.frac (117096817830272578809987531650320637271253199023571352424161192598089688718697922471018354326985601072945769129556073186150087994477048652515453406080396564970982610426353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-121614497821580231191487456826100597274870197858907323539009717340934784050564026216807050972806759943396250543930791979175650228156448191480574138052874177 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (117096817830454472820861875998086824305473990824399354197818439224514964331215187784890107181317827011577864017418534420116841595969250075905974511995944970447141170980367 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G006082F00AtanSeries.hi) = N3.frac (117096817830454472820861875998086824305473990824399354197818439224514964331215187784890107181317827011577864017418534420116841595969250075905974511995944970447141170980367) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082F00AtanShifted.lo = N3.frac (117096817830272578809987531650320637271253199023571352424161192598089688718697922471018354326985601072945769129556073186150087994477048652515453406080396564970982610426353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c5703f4a1174e41
  have hBridge21 : q11EdgeS005G006082F00AtanShifted.hi = N3.frac (117096817830454472820861875998086824305473990824399354197818439224514964331215187784890107181317827011577864017418534420116841595969250075905974511995944970447141170980367) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89230ffb84de32c9
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (117096817830272578809987531650320637271253199023571352424161192598089688718697922471018354326985601072945769129556073186150087994477048652515453406080396564970982610426353 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (117096817830272578809987531650320637271253199023571352424161192598089688718697922471018354326985601072945769129556073186150087994477048652515453406080396564970982610426353 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G006082F00AtanSeries.lo) = q11EdgeS005G006082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (117096817830454472820861875998086824305473990824399354197818439224514964331215187784890107181317827011577864017418534420116841595969250075905974511995944970447141170980367 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (117096817830454472820861875998086824305473990824399354197818439224514964331215187784890107181317827011577864017418534420116841595969250075905974511995944970447141170980367 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G006082F00AtanSeries.hi) = q11EdgeS005G006082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a9fd6d843a6da166 : q11EdgeS005G006082F00AtanPositive.lo = N3.frac (197049408548404263751037112552604886536125304069425604540893886169807642469250058154354222621469273567397244842144360198077456573786230818830133506377196090526775383546353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a393ee62fc001bb : q11EdgeS005G006082F00AtanPositive.hi = N3.frac (197049408548586157762911415396008292201902249094900953345608523753291361640810528625533174551180246829466276180940119180246125937855241211666524507862334119552244813276687) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F00AtanPositive_exact : atanP q11EdgeS005G006082F00AtanMagnitude = q11EdgeS005G006082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082F00AtanMagnitude q11EdgeS005G006082F00AtanReduced q11EdgeS005G006082F00AtanShifted q11EdgeS005G006082F00AtanPositive
    q11EdgeS005G006082F00AtanReduced_exact q11EdgeS005G006082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F00AtanMagnitude = N3.frac (16041304267215334710021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 10636505815850000000000 < (16041304267215334710021 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G006082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G006082F00AtanShifted.lo = N3.frac (117096817830272578809987531650320637271253199023571352424161192598089688718697922471018354326985601072945769129556073186150087994477048652515453406080396564970982610426353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c5703f4a1174e41
  have hBridge24 : q11EdgeS005G006082F00AtanShifted.hi = N3.frac (117096817830454472820861875998086824305473990824399354197818439224514964331215187784890107181317827011577864017418534420116841595969250075905974511995944970447141170980367) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89230ffb84de32c9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (117096817830454472820861875998086824305473990824399354197818439224514964331215187784890107181317827011577864017418534420116841595969250075905974511995944970447141170980367 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (197049408548404263751037112552604886536125304069425604540893886169807642469250058154354222621469273567397244842144360198077456573786230818830133506377196090526775383546353 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G006082F00AtanShifted.hi) = N3.frac (197049408548404263751037112552604886536125304069425604540893886169807642469250058154354222621469273567397244842144360198077456573786230818830133506377196090526775383546353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (117096817830272578809987531650320637271253199023571352424161192598089688718697922471018354326985601072945769129556073186150087994477048652515453406080396564970982610426353 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (197049408548586157762911415396008292201902249094900953345608523753291361640810528625533174551180246829466276180940119180246125937855241211666524507862334119552244813276687 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G006082F00AtanShifted.lo) = N3.frac (197049408548586157762911415396008292201902249094900953345608523753291361640810528625533174551180246829466276180940119180246125937855241211666524507862334119552244813276687) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G006082F00AtanPositive.lo = N3.frac (197049408548404263751037112552604886536125304069425604540893886169807642469250058154354222621469273567397244842144360198077456573786230818830133506377196090526775383546353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9fd6d843a6da166
  have hBridge46 : q11EdgeS005G006082F00AtanPositive.hi = N3.frac (197049408548586157762911415396008292201902249094900953345608523753291361640810528625533174551180246829466276180940119180246125937855241211666524507862334119552244813276687) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a393ee62fc001bb
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (197049408548404263751037112552604886536125304069425604540893886169807642469250058154354222621469273567397244842144360198077456573786230818830133506377196090526775383546353 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (197049408548404263751037112552604886536125304069425604540893886169807642469250058154354222621469273567397244842144360198077456573786230818830133506377196090526775383546353 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G006082F00AtanShifted.hi) = q11EdgeS005G006082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (197049408548586157762911415396008292201902249094900953345608523753291361640810528625533174551180246829466276180940119180246125937855241211666524507862334119552244813276687 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (197049408548586157762911415396008292201902249094900953345608523753291361640810528625533174551180246829466276180940119180246125937855241211666524507862334119552244813276687 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G006082F00AtanShifted.lo) = q11EdgeS005G006082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G006082F00AtanValue_exact : atanI q11EdgeS005G006082F00AtanArgument = q11EdgeS005G006082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082F00AtanArgument q11EdgeS005G006082F00AtanMagnitude q11EdgeS005G006082F00AtanPositive q11EdgeS005G006082F00AtanValue
    q11EdgeS005G006082F00AtanMagnitude_exact q11EdgeS005G006082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F00AtanArgument = N3.frac (16041304267215334710021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10636505815850000000000 ≤ (16041304267215334710021 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082F00AtanPositive.lo = N3.frac (197049408548404263751037112552604886536125304069425604540893886169807642469250058154354222621469273567397244842144360198077456573786230818830133506377196090526775383546353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9fd6d843a6da166
  have hBridge10 : q11EdgeS005G006082F00AtanPositive.hi = N3.frac (197049408548586157762911415396008292201902249094900953345608523753291361640810528625533174551180246829466276180940119180246125937855241211666524507862334119552244813276687) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a393ee62fc001bb
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1083335542878 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (197049408548404263751037112552604886536125304069425604540893886169807642469250058154354222621469273567397244842144360198077456573786230818830133506377196090526775383546353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31133172429344117964724025702887537437715560132472870946875127559184447448073002828617701829722917849225430257974432805942127973908711253256569692046255275377314578300928 rfl
  have hInt13 : (197049408548404263751037112552604886536125304069425604540893886169807642469250058154354222621469273567397244842144360198077456573786230818830133506377196090526775383546353 : Int) * 1099511627776 < ((1083335542878 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 168858526698099608346506619226581868773762631279215840861765903902255367627676461858769588356936631791157722257387361083231851140009213456605604143217744724622685421699071 rfl
  have hBridge14 : (rdn q11EdgeS005G006082F00AtanPositive.lo) = N3.frac (1083335542878) 1099511627776 := root129_rdn_cert (1083335542878 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1083335542880 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (197049408548586157762911415396008292201902249094900953345608523753291361640810528625533174551180246829466276180940119180246125937855241211666524507862334119552244813276687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31136054380522183709157168173887971919103921153951271728325255214655726154674668167398960229796653207723775832259249992228532684992266235517343622616482920703299642458111 rfl
  have hInt17 : (197049408548586157762911415396008292201902249094900953345608523753291361640810528625533174551180246829466276180940119180246125937855241211666524507862334119552244813276687 : Int) * 1099511627776 ≤ (1083335542880 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 168855644746921542602073476755581434292374270257737440080315776246784088921074796519988329956862896432659376683102543896945446428925658474344830212647517079296700357541888 rfl
  have hBridge18 : (rup q11EdgeS005G006082F00AtanPositive.hi) = N3.frac (1083335542880) 1099511627776 := root129_rup_cert (1083335542880 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082F00AtanValue.lo = N3.frac (541667771439) (549755813888) := by simp only [q11EdgeS005G006082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082F00AtanValue.hi = N3.frac (33854235715) (34359738368) := by simp only [q11EdgeS005G006082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1083335542878 : Int) * 549755813888 = (541667771439 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082F00AtanPositive.lo) = q11EdgeS005G006082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1083335542880 : Int) * 34359738368 = (33854235715 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082F00AtanPositive.hi) = q11EdgeS005G006082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082F00 : EV := ⟨⟨((358900798419 : Rat) / 549755813888), ((717801596843 : Rat) / 1099511627776)⟩, ⟨((1595985919219 : Rat) / 2199023255552), ((1595985919221 : Rat) / 2199023255552)⟩, ⟨((541667771439 : Rat) / 549755813888), ((33854235715 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS005G006082F00AtU_exact : edge q11EdgeS005G006082F00U q11EdgeS005G006082Y = q11EdgeS005G006082F00 := by
  refine q11Edge082_exact q11EdgeS005G006082F00U q11EdgeS005G006082Y q11EdgeS005G006082F00LogArgument q11EdgeS005G006082F00AtanArgument q11EdgeS005G006082F00LogValue q11EdgeS005G006082F00AtanValue q11EdgeS005G006082F00
    q11EdgeS005G006082F00LogArgument_exact q11EdgeS005G006082F00AtanArgument_exact q11EdgeS005G006082F00LogValue_exact q11EdgeS005G006082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F00U = N3.frac (16041304267215334710021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (9314763485464078645000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 9314763485464078645000 ≤ (16041304267215334710021 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082F00LogValue.lo = N3.frac (1595985919219) (1099511627776) := by simp only [q11EdgeS005G006082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082F00LogValue.hi = N3.frac (1595985919221) (1099511627776) := by simp only [q11EdgeS005G006082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1595985919219 : Int) * (2199023255552 : Int) = (1595985919219 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.lo) = N3.frac (1595985919219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1595985919221 : Int) * (2199023255552 : Int) = (1595985919221 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.hi) = N3.frac (1595985919221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082F00AtanValue.lo = N3.frac (541667771439) (549755813888) := by simp only [q11EdgeS005G006082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082F00AtanValue.hi = N3.frac (33854235715) (34359738368) := by simp only [q11EdgeS005G006082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1595985919219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-603037336333 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.lo) - (1 : Rat)) = N3.frac (-603037336333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (16041304267215334710021 : Int) * (-603037336333 : Int) * (20483381524502112851480060887040000 : Int) = (-9673505396608721902862102802492993 : Int) * 9314763485464078645000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.lo) - (1 : Rat))) = N3.frac (-9673505396608721902862102802492993) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (541667771439 : Int) * (8001320908008637832609398784 : Int) = (9002269376827237536731484375 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082F00AtanValue.lo) = N3.frac (9002269376827237536731484375) (8001320908008637832609398784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-9673505396608721902862102802492993 : Int) * 8001320908008637832609398784 + (9002269376827237536731484375 : Int) * 20483381524502112851480060887040000) * (20483381524502112851480060887040000 : Int) = (13372304208069006191170497197507007 : Int) * 20483381524502112851480060887040000 * 8001320908008637832609398784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F00AtanValue.lo)) = N3.frac (13372304208069006191170497197507007) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1595985919221 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-603037336331 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.hi) - (1 : Rat)) = N3.frac (-603037336331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (16041304267215334710021 : Int) * (-603037336331 : Int) * (20483381524502112851480060887040000 : Int) = (-9673505396576639294327672133072951 : Int) * 9314763485464078645000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.hi) - (1 : Rat))) = N3.frac (-9673505396576639294327672133072951) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (500082556750539864538087424 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (33854235715 : Int) * (500082556750539864538087424 : Int) = (562641836052741067316796875 : Int) * 1862952697092815729 * 34359738368 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082F00AtanValue.hi) = N3.frac (562641836052741067316796875) (500082556750539864538087424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (500082556750539864538087424 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-9673505396576639294327672133072951 : Int) * 500082556750539864538087424 + (562641836052741067316796875 : Int) * 20483381524502112851480060887040000) * (20483381524502112851480060887040000 : Int) = (13372304208143634822968327866927049 : Int) * 20483381524502112851480060887040000 * 500082556750539864538087424 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F00AtanValue.hi)) = N3.frac (13372304208143634822968327866927049) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (20483381524502112851480060887040000 : Nat) := by decide +kernel
  have hInt79 : (717801596838 : Int) * 20483381524502112851480060887040000 ≤ (13372304208069006191170497197507007 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (13372304208069006191170497197507007 : Int) * 1099511627776 < ((717801596838 : Int)+1) * 20483381524502112851480060887040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F00AtanValue.lo))) = N3.frac (717801596838) 1099511627776 := root129_rdn_cert (717801596838 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (20483381524502112851480060887040000 : Nat) := by decide +kernel
  have hInt83 : ((717801596843 : Int)-1) * 20483381524502112851480060887040000 < (13372304208143634822968327866927049 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (13372304208143634822968327866927049 : Int) * 1099511627776 ≤ (717801596843 : Int) * 20483381524502112851480060887040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F00AtanValue.hi))) = N3.frac (717801596843) 1099511627776 := root129_rup_cert (717801596843 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082F00.g.lo = N3.frac (358900798419) (549755813888) := by simp only [q11EdgeS005G006082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (717801596838 : Int) * 549755813888 = (358900798419 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F00AtanValue.lo))) = q11EdgeS005G006082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082F00.g.hi = N3.frac (717801596843) (1099511627776) := by simp only [q11EdgeS005G006082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (717801596843 : Int) * 1099511627776 = (717801596843 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F00AtanValue.hi))) = q11EdgeS005G006082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082F00.l.lo = N3.frac (1595985919219) (2199023255552) := by simp only [q11EdgeS005G006082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1595985919219 : Int) * 2199023255552 = (1595985919219 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.lo) = q11EdgeS005G006082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082F00.l.hi = N3.frac (1595985919221) (2199023255552) := by simp only [q11EdgeS005G006082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1595985919221 : Int) * 2199023255552 = (1595985919221 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F00LogValue.hi) = q11EdgeS005G006082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082F00.a.lo = N3.frac (541667771439) (549755813888) := by simp only [q11EdgeS005G006082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (541667771439 : Int) * 549755813888 = (541667771439 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082F00AtanValue.lo = q11EdgeS005G006082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082F00.a.hi = N3.frac (33854235715) (34359738368) := by simp only [q11EdgeS005G006082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (33854235715 : Int) * 34359738368 = (33854235715 : Int) * 34359738368 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082F00AtanValue.hi = q11EdgeS005G006082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082F00_exact : edge (q11EdgeS005G006082X + frequencyEdge 0) q11EdgeS005G006082Y = q11EdgeS005G006082F00 := by
  rw [q11EdgeS005G006082F00U_exact]
  exact q11EdgeS005G006082F00AtU_exact

end Li2Lean.P0.Q11Data
end
