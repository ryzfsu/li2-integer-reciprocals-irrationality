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

def q11EdgeS005G031082F01U : Rat := ((664532175848743540861 : Rat) / 455325664616049445000)
def q11EdgeS005G031082F01LogArgument : Rat := ((486238744958734644392670644128267976621321 : Rat) / 207321460858047141582429878684808025000000)
def q11EdgeS005G031082F01AtanArgument : Rat := ((664532175848743540861 : Rat) / 211271702365625000000)
theorem q11EdgeS005G031082F01U_exact : q11EdgeS005G031082X + frequencyEdge 1 = q11EdgeS005G031082F01U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 2 + (3 : Int) * 455325664616049445000) * (455325664616049445000 : Int) = (664532175848743540861 : Int) * 455325664616049445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X + frequencyEdge 1) = N3.frac (664532175848743540861) (455325664616049445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082F01U = N3.frac (664532175848743540861) (455325664616049445000) := by simp only [q11EdgeS005G031082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (664532175848743540861 : Int) * 455325664616049445000 = (664532175848743540861 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X + frequencyEdge 1) = q11EdgeS005G031082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082F01LogArgument_exact : q11EdgeS005G031082F01U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082F01LogArgument := by
  have hBridge1 : q11EdgeS005G031082F01U = N3.frac (664532175848743540861) (455325664616049445000) := by simp only [q11EdgeS005G031082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (664532175848743540861 : Int) * (664532175848743540861 : Int) * (207321460858047141582429878684808025000000 : Int) = (441603012738265408171489003503267976621321 : Int) * 455325664616049445000 * 455325664616049445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F01U * q11EdgeS005G031082F01U) = N3.frac (441603012738265408171489003503267976621321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01U ^ 2) = (q11EdgeS005G031082F01U * q11EdgeS005G031082F01U) := pow_two q11EdgeS005G031082F01U
  have hBridge8 : (q11EdgeS005G031082F01U ^ 2) = N3.frac (441603012738265408171489003503267976621321) (207321460858047141582429878684808025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((441603012738265408171489003503267976621321 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 207321460858047141582429878684808025000000) * (207321460858047141582429878684808025000000 : Int) = (486238744958734644392670644128267976621321 : Int) * 207321460858047141582429878684808025000000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082F01U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (486238744958734644392670644128267976621321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082F01LogArgument = N3.frac (486238744958734644392670644128267976621321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (486238744958734644392670644128267976621321 : Int) * 207321460858047141582429878684808025000000 = (486238744958734644392670644128267976621321 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082F01U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082F01AtanArgument_exact : q11EdgeS005G031082F01U / q11EdgeS005G031082Y = q11EdgeS005G031082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G031082F01U = N3.frac (664532175848743540861) (455325664616049445000) := by simp only [q11EdgeS005G031082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (664532175848743540861 : Int) * 91065132923209889 * (211271702365625000000 : Int) = (664532175848743540861 : Int) * 455325664616049445000 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F01U / q11EdgeS005G031082Y) = N3.frac (664532175848743540861) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082F01AtanArgument = N3.frac (664532175848743540861) (211271702365625000000) := by simp only [q11EdgeS005G031082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (664532175848743540861 : Int) * 211271702365625000000 = (664532175848743540861 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082F01U / q11EdgeS005G031082Y) = q11EdgeS005G031082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082F01LogK : Int := 1
def q11EdgeS005G031082F01LogDown : Rat := ((644681394469 : Rat) / 549755813888)
def q11EdgeS005G031082F01LogUp : Rat := ((1289362788939 : Rat) / 1099511627776)
def q11EdgeS005G031082F01LogY : Rat := ((94925580581 : Rat) / 1194437208357)
theorem q11EdgeS005G031082F01LogK_exact : logRed q11EdgeS005G031082F01LogArgument = q11EdgeS005G031082F01LogK := by
  have hBridge1 : q11EdgeS005G031082F01LogArgument = N3.frac (486238744958734644392670644128267976621321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207321460858047141582429878684808025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-62109979650917142179860049755215563486919 : Int) * 486238744958734644392670644128267976621321 + (145668848897184881399302554409657469612128 : Int) * 207321460858047141582429878684808025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082F01LogArgument.num = (486238744958734644392670644128267976621321 : Int) ∧ q11EdgeS005G031082F01LogArgument.den = (207321460858047141582429878684808025000000 : Nat) := N3.canonical hInt2 (-62109979650917142179860049755215563486919) (145668848897184881399302554409657469612128) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 486238744958734644392670644128267976621321 := by decide +kernel
  have hInt6 : (486238744958734644392670644128267976621321 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 486238744958734644392670644128267976621321 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 207321460858047141582429878684808025000000 := by decide +kernel
  have hInt9 : (207321460858047141582429878684808025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 207321460858047141582429878684808025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (414642921716094283164859757369616050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (486238744958734644392670644128267976621321 : Int) * 1 * (414642921716094283164859757369616050000000 : Int) = (486238744958734644392670644128267976621321 : Int) * 207321460858047141582429878684808025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082F01LogArgument / pow2z (1 : Int)) = N3.frac (486238744958734644392670644128267976621321) (414642921716094283164859757369616050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (414642921716094283164859757369616050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (486238744958734644392670644128267976621321 : Int) * 3 ≤ (4 : Int) * 414642921716094283164859757369616050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G031082F01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (414642921716094283164859757369616050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 414642921716094283164859757369616050000000 ≤ (486238744958734644392670644128267976621321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G031082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 486238744958734644392670644128267976621321 : Int) - (Nat.log2 207321460858047141582429878684808025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G031082F01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G031082F01LogDown_exact : rdn (q11EdgeS005G031082F01LogArgument / pow2z q11EdgeS005G031082F01LogK) = q11EdgeS005G031082F01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G031082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G031082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F01LogArgument = N3.frac (486238744958734644392670644128267976621321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (414642921716094283164859757369616050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (486238744958734644392670644128267976621321 : Int) * 1 * (414642921716094283164859757369616050000000 : Int) = (486238744958734644392670644128267976621321 : Int) * 207321460858047141582429878684808025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F01LogArgument / pow2z q11EdgeS005G031082F01LogK) = N3.frac (486238744958734644392670644128267976621321) (414642921716094283164859757369616050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (414642921716094283164859757369616050000000 : Nat) := by decide +kernel
  have hInt17 : (1289362788938 : Int) * 414642921716094283164859757369616050000000 ≤ (486238744958734644392670644128267976621321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (486238744958734644392670644128267976621321 : Int) * 1099511627776 < ((1289362788938 : Int)+1) * 414642921716094283164859757369616050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G031082F01LogArgument / pow2z q11EdgeS005G031082F01LogK)) = N3.frac (1289362788938) 1099511627776 := root129_rdn_cert (1289362788938 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082F01LogDown = N3.frac (644681394469) (549755813888) := by simp only [q11EdgeS005G031082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1289362788938 : Int) * 549755813888 = (644681394469 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G031082F01LogArgument / pow2z q11EdgeS005G031082F01LogK)) = q11EdgeS005G031082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082F01LogUp_exact : rup (q11EdgeS005G031082F01LogArgument / pow2z q11EdgeS005G031082F01LogK) = q11EdgeS005G031082F01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G031082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G031082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F01LogArgument = N3.frac (486238744958734644392670644128267976621321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (414642921716094283164859757369616050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (486238744958734644392670644128267976621321 : Int) * 1 * (414642921716094283164859757369616050000000 : Int) = (486238744958734644392670644128267976621321 : Int) * 207321460858047141582429878684808025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F01LogArgument / pow2z q11EdgeS005G031082F01LogK) = N3.frac (486238744958734644392670644128267976621321) (414642921716094283164859757369616050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (414642921716094283164859757369616050000000 : Nat) := by decide +kernel
  have hInt17 : ((1289362788939 : Int)-1) * 414642921716094283164859757369616050000000 < (486238744958734644392670644128267976621321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (486238744958734644392670644128267976621321 : Int) * 1099511627776 ≤ (1289362788939 : Int) * 414642921716094283164859757369616050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G031082F01LogArgument / pow2z q11EdgeS005G031082F01LogK)) = N3.frac (1289362788939) 1099511627776 := root129_rup_cert (1289362788939 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082F01LogUp = N3.frac (1289362788939) (1099511627776) := by simp only [q11EdgeS005G031082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1289362788939 : Int) * 1099511627776 = (1289362788939 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G031082F01LogArgument / pow2z q11EdgeS005G031082F01LogK)) = q11EdgeS005G031082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082F01LogY_exact : logCoordinate q11EdgeS005G031082F01LogDown = q11EdgeS005G031082F01LogY := by
  have hBridge1 : q11EdgeS005G031082F01LogDown = N3.frac (644681394469) (549755813888) := by simp only [q11EdgeS005G031082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((644681394469 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (94925580581 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082F01LogDown - (1 : Rat)) = N3.frac (94925580581) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((644681394469 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1194437208357 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082F01LogDown + (1 : Rat)) = N3.frac (1194437208357) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (94925580581 : Int) * 549755813888 * (1194437208357 : Int) = (94925580581 : Int) * 549755813888 * (1194437208357 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082F01LogDown - (1 : Rat)) / (q11EdgeS005G031082F01LogDown + (1 : Rat))) = N3.frac (94925580581) (1194437208357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082F01LogDown = ((q11EdgeS005G031082F01LogDown - (1 : Rat)) / (q11EdgeS005G031082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082F01LogDown = N3.frac (94925580581) (1194437208357) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (94925580581 : Int) * 1194437208357 = (94925580581 : Int) * 1194437208357 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082F01LogDown = q11EdgeS005G031082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082F01LogH0 : Rat := ((2280398830336729544133845432210760118043695344826469050025198856264229854747038468187273108783716854144962089422969720266668 : Rat) / 2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865)
def q11EdgeS005G031082F01LogH1 : Rat := ((533698745197393787093711682267490112771990453057479955963920774787535878104076478287264172081882923 : Rat) / 1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385)
def q11EdgeS005G031082F01LogH2 : Rat := ((224613146145689635733600769960115947107672937407418765001349645555263377248 : Rat) / 1117997087802763754916962902784416042133288291215132628617984369071104801865)
def q11EdgeS005G031082F01LogH3 : Rat := ((22500137104802069583515702122611093021948872818375 : Rat) / 156727072089212117438323830895173980919595696817277)
def q11EdgeS005G031082F01LogH4 : Rat := ((1752731164935784117301332 : Rat) / 15693482691784297737033939)
def q11EdgeS005G031082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082F01LogP1 : Rat := ((9010865848639924297561 : Rat) / 1426680244707663430639449)
def q11EdgeS005G031082F01LogP2 : Rat := ((81195703342185303100805112300064939270548721 : Rat) / 2035416520639118408289919881755506245709035023601)
def q11EdgeS005G031082F01LogP3 : Rat := ((731643590302396108824792557833940476117358279596370422020951969481 : Rat) / 2903888539747438324459643903336145563982566990169175658748011348236635849)
def q11EdgeS005G031082F01LogP4 : Rat := ((6592742241232161600166683576585304182304188188459055854215618023161595999982648434735841 : Rat) / 4142920412490654733347288093418248757593006332412487891312457171055829024973286441182870627007201)
def q11EdgeS005G031082F01LogP5 : Rat := ((59406315910404718349880223970783312643277681220607217256003993677638292565524231121832410236244917204515583801 : Rat) / 5910622707896541214661001800249255883506195491459504488425533539295953503980494508269299870289173039119155933928557672249)
def q11EdgeS005G031082F01LogP6 : Rat := ((535302343230580449416647222670189451058606330021590648118208614161874085339687965875606894743668156333349720160669166989132755409361 : Rat) / 8432568651276509689574110646709153849073380772904406932854957218870831582888980114214918325638165084734425750374370016012716988847225429031950801)
theorem q11EdgeS005G031082F01LogH6_exact : hsum (q11EdgeS005G031082F01LogY ^ 2) 6 0 = q11EdgeS005G031082F01LogH6 := by
  have hBridge1 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge8 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082F01LogH5_exact : hsum (q11EdgeS005G031082F01LogY ^ 2) 5 1 = q11EdgeS005G031082F01LogH5 := by
  have hBridge1 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge8 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9010865848639924297561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1426680244707663430639449 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH6)) = q11EdgeS005G031082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F01LogY ^ 2) 5 0 q11EdgeS005G031082F01LogH6 q11EdgeS005G031082F01LogH5 q11EdgeS005G031082F01LogH6_exact hBridge32
theorem q11EdgeS005G031082F01LogH4_exact : hsum (q11EdgeS005G031082F01LogY ^ 2) 4 2 = q11EdgeS005G031082F01LogH4 := by
  have hBridge1 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge8 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F01LogH4 = N3.frac (1752731164935784117301332) (15693482691784297737033939) := by simp only [q11EdgeS005G031082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15693482691784297737033939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9010865848639924297561 : Int) * (1 : Int) * (15693482691784297737033939 : Int) = (9010865848639924297561 : Int) * 1426680244707663430639449 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH5) = N3.frac (9010865848639924297561) (15693482691784297737033939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15693482691784297737033939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15693482691784297737033939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15693482691784297737033939 + (9010865848639924297561 : Int) * 9) * (15693482691784297737033939 : Int) = (1752731164935784117301332 : Int) * 9 * 15693482691784297737033939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH5)) = N3.frac (1752731164935784117301332) (15693482691784297737033939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15693482691784297737033939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15693482691784297737033939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1752731164935784117301332 : Int) * 15693482691784297737033939 = (1752731164935784117301332 : Int) * 15693482691784297737033939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH5)) = q11EdgeS005G031082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F01LogY ^ 2) 4 1 q11EdgeS005G031082F01LogH5 q11EdgeS005G031082F01LogH4 q11EdgeS005G031082F01LogH5_exact hBridge32
theorem q11EdgeS005G031082F01LogH3_exact : hsum (q11EdgeS005G031082F01LogY ^ 2) 3 3 = q11EdgeS005G031082F01LogH3 := by
  have hBridge1 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge8 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F01LogH3 = N3.frac (22500137104802069583515702122611093021948872818375) (156727072089212117438323830895173980919595696817277) := by simp only [q11EdgeS005G031082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F01LogH4 = N3.frac (1752731164935784117301332) (15693482691784297737033939) := by simp only [q11EdgeS005G031082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15693482691784297737033939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22389581727030302491189118699310568702799385259611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9010865848639924297561 : Int) * (1752731164935784117301332 : Int) * (22389581727030302491189118699310568702799385259611 : Int) = (15793625395966727475226203328646331307069651252 : Int) * 1426680244707663430639449 * 15693482691784297737033939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH4) = N3.frac (15793625395966727475226203328646331307069651252) (22389581727030302491189118699310568702799385259611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22389581727030302491189118699310568702799385259611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (156727072089212117438323830895173980919595696817277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22389581727030302491189118699310568702799385259611 + (15793625395966727475226203328646331307069651252 : Int) * 7) * (156727072089212117438323830895173980919595696817277 : Int) = (22500137104802069583515702122611093021948872818375 : Int) * 7 * 22389581727030302491189118699310568702799385259611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH4)) = N3.frac (22500137104802069583515702122611093021948872818375) (156727072089212117438323830895173980919595696817277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156727072089212117438323830895173980919595696817277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (156727072089212117438323830895173980919595696817277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22500137104802069583515702122611093021948872818375 : Int) * 156727072089212117438323830895173980919595696817277 = (22500137104802069583515702122611093021948872818375 : Int) * 156727072089212117438323830895173980919595696817277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH4)) = q11EdgeS005G031082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F01LogY ^ 2) 3 2 q11EdgeS005G031082F01LogH4 q11EdgeS005G031082F01LogH3 q11EdgeS005G031082F01LogH4_exact hBridge32
theorem q11EdgeS005G031082F01LogH2_exact : hsum (q11EdgeS005G031082F01LogY ^ 2) 2 4 = q11EdgeS005G031082F01LogH2 := by
  have hBridge1 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge8 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F01LogH2 = N3.frac (224613146145689635733600769960115947107672937407418765001349645555263377248) (1117997087802763754916962902784416042133288291215132628617984369071104801865) := by simp only [q11EdgeS005G031082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F01LogH3 = N3.frac (22500137104802069583515702122611093021948872818375) (156727072089212117438323830895173980919595696817277) := by simp only [q11EdgeS005G031082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (156727072089212117438323830895173980919595696817277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (223599417560552750983392580556883208426657658243026525723596873814220960373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9010865848639924297561 : Int) * (22500137104802069583515702122611093021948872818375 : Int) * (223599417560552750983392580556883208426657658243026525723596873814220960373 : Int) = (202745717027376950041637880646547736203055832878447855550554348208483375 : Int) * 1426680244707663430639449 * 156727072089212117438323830895173980919595696817277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH3) = N3.frac (202745717027376950041637880646547736203055832878447855550554348208483375) (223599417560552750983392580556883208426657658243026525723596873814220960373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (223599417560552750983392580556883208426657658243026525723596873814220960373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1117997087802763754916962902784416042133288291215132628617984369071104801865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 223599417560552750983392580556883208426657658243026525723596873814220960373 + (202745717027376950041637880646547736203055832878447855550554348208483375 : Int) * 5) * (1117997087802763754916962902784416042133288291215132628617984369071104801865 : Int) = (224613146145689635733600769960115947107672937407418765001349645555263377248 : Int) * 5 * 223599417560552750983392580556883208426657658243026525723596873814220960373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH3)) = N3.frac (224613146145689635733600769960115947107672937407418765001349645555263377248) (1117997087802763754916962902784416042133288291215132628617984369071104801865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1117997087802763754916962902784416042133288291215132628617984369071104801865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1117997087802763754916962902784416042133288291215132628617984369071104801865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (224613146145689635733600769960115947107672937407418765001349645555263377248 : Int) * 1117997087802763754916962902784416042133288291215132628617984369071104801865 = (224613146145689635733600769960115947107672937407418765001349645555263377248 : Int) * 1117997087802763754916962902784416042133288291215132628617984369071104801865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH3)) = q11EdgeS005G031082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F01LogY ^ 2) 2 3 q11EdgeS005G031082F01LogH3 q11EdgeS005G031082F01LogH2 q11EdgeS005G031082F01LogH3_exact hBridge32
theorem q11EdgeS005G031082F01LogH1_exact : hsum (q11EdgeS005G031082F01LogY ^ 2) 1 5 = q11EdgeS005G031082F01LogH1 := by
  have hBridge1 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge8 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F01LogH1 = N3.frac (533698745197393787093711682267490112771990453057479955963920774787535878104076478287264172081882923) (1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385) := by simp only [q11EdgeS005G031082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F01LogH2 = N3.frac (224613146145689635733600769960115947107672937407418765001349645555263377248) (1117997087802763754916962902784416042133288291215132628617984369071104801865) := by simp only [q11EdgeS005G031082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1117997087802763754916962902784416042133288291215132628617984369071104801865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9010865848639924297561 : Int) * (224613146145689635733600769960115947107672937407418765001349645555263377248 : Int) * (1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 : Int) = (2023958927759762980809710278814855547554640397877343245488771168704486565838051668795774949292128 : Int) * 1426680244707663430639449 * 1117997087802763754916962902784416042133288291215132628617984369071104801865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH2) = N3.frac (2023958927759762980809710278814855547554640397877343245488771168704486565838051668795774949292128) (1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 + (2023958927759762980809710278814855547554640397877343245488771168704486565838051668795774949292128 : Int) * 3) * (1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 : Int) = (533698745197393787093711682267490112771990453057479955963920774787535878104076478287264172081882923 : Int) * 3 * 1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH2)) = N3.frac (533698745197393787093711682267490112771990453057479955963920774787535878104076478287264172081882923) (1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (533698745197393787093711682267490112771990453057479955963920774787535878104076478287264172081882923 : Int) * 1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 = (533698745197393787093711682267490112771990453057479955963920774787535878104076478287264172081882923 : Int) * 1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH2)) = q11EdgeS005G031082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F01LogY ^ 2) 1 4 q11EdgeS005G031082F01LogH2 q11EdgeS005G031082F01LogH1 q11EdgeS005G031082F01LogH2_exact hBridge32
theorem q11EdgeS005G031082F01LogH0_exact : hsum (q11EdgeS005G031082F01LogY ^ 2) 0 6 = q11EdgeS005G031082F01LogH0 := by
  have hBridge1 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge8 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F01LogH0 = N3.frac (2280398830336729544133845432210760118043695344826469050025198856264229854747038468187273108783716854144962089422969720266668) (2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865) := by simp only [q11EdgeS005G031082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F01LogH1 = N3.frac (533698745197393787093711682267490112771990453057479955963920774787535878104076478287264172081882923) (1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385) := by simp only [q11EdgeS005G031082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9010865848639924297561 : Int) * (533698745197393787093711682267490112771990453057479955963920774787535878104076478287264172081882923 : Int) * (2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 : Int) = (4809087796561176489359739114796602893810080614559821981368443635287755714548082503592658722385234084087054860475016450803 : Int) * 1426680244707663430639449 * 1595024358808902072338705915966025771673307437978807838155296010856494174614715279855405191397772385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH1) = N3.frac (4809087796561176489359739114796602893810080614559821981368443635287755714548082503592658722385234084087054860475016450803) (2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 + (4809087796561176489359739114796602893810080614559821981368443635287755714548082503592658722385234084087054860475016450803 : Int) * 1) * (2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 : Int) = (2280398830336729544133845432210760118043695344826469050025198856264229854747038468187273108783716854144962089422969720266668 : Int) * 1 * 2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH1)) = N3.frac (2280398830336729544133845432210760118043695344826469050025198856264229854747038468187273108783716854144962089422969720266668) (2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2280398830336729544133845432210760118043695344826469050025198856264229854747038468187273108783716854144962089422969720266668 : Int) * 2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 = (2280398830336729544133845432210760118043695344826469050025198856264229854747038468187273108783716854144962089422969720266668 : Int) * 2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082F01LogY ^ 2) * q11EdgeS005G031082F01LogH1)) = q11EdgeS005G031082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F01LogY ^ 2) 0 5 q11EdgeS005G031082F01LogH1 q11EdgeS005G031082F01LogH0 q11EdgeS005G031082F01LogH1_exact hBridge32
theorem q11EdgeS005G031082F01LogP0_exact : (q11EdgeS005G031082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082F01LogP0 := by
  have hBridge1 : q11EdgeS005G031082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082F01LogP1_exact : (q11EdgeS005G031082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082F01LogP1 := by
  have hBridge1 : q11EdgeS005G031082F01LogP1 = N3.frac (9010865848639924297561) (1426680244707663430639449) := by simp only [q11EdgeS005G031082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge10 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9010865848639924297561 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1 * 1426680244707663430639449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F01LogP0 * (q11EdgeS005G031082F01LogY ^ 2)) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9010865848639924297561 : Int) * 1426680244707663430639449 = (9010865848639924297561 : Int) * 1426680244707663430639449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F01LogP0 * (q11EdgeS005G031082F01LogY ^ 2)) = q11EdgeS005G031082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F01LogY ^ 2) 0 q11EdgeS005G031082F01LogP0 q11EdgeS005G031082F01LogP1 q11EdgeS005G031082F01LogP0_exact hBridge19
theorem q11EdgeS005G031082F01LogP2_exact : (q11EdgeS005G031082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082F01LogP2 := by
  have hBridge1 : q11EdgeS005G031082F01LogP2 = N3.frac (81195703342185303100805112300064939270548721) (2035416520639118408289919881755506245709035023601) := by simp only [q11EdgeS005G031082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F01LogP1 = N3.frac (9010865848639924297561) (1426680244707663430639449) := by simp only [q11EdgeS005G031082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge10 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge9.trans hBridge8
  have hInt11 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2035416520639118408289919881755506245709035023601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9010865848639924297561 : Int) * (9010865848639924297561 : Int) * (2035416520639118408289919881755506245709035023601 : Int) = (81195703342185303100805112300064939270548721 : Int) * 1426680244707663430639449 * 1426680244707663430639449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F01LogP1 * (q11EdgeS005G031082F01LogY ^ 2)) = N3.frac (81195703342185303100805112300064939270548721) (2035416520639118408289919881755506245709035023601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2035416520639118408289919881755506245709035023601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2035416520639118408289919881755506245709035023601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (81195703342185303100805112300064939270548721 : Int) * 2035416520639118408289919881755506245709035023601 = (81195703342185303100805112300064939270548721 : Int) * 2035416520639118408289919881755506245709035023601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F01LogP1 * (q11EdgeS005G031082F01LogY ^ 2)) = q11EdgeS005G031082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F01LogY ^ 2) 1 q11EdgeS005G031082F01LogP1 q11EdgeS005G031082F01LogP2 q11EdgeS005G031082F01LogP1_exact hBridge19
theorem q11EdgeS005G031082F01LogP3_exact : (q11EdgeS005G031082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082F01LogP3 := by
  have hBridge1 : q11EdgeS005G031082F01LogP3 = N3.frac (731643590302396108824792557833940476117358279596370422020951969481) (2903888539747438324459643903336145563982566990169175658748011348236635849) := by simp only [q11EdgeS005G031082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F01LogP2 = N3.frac (81195703342185303100805112300064939270548721) (2035416520639118408289919881755506245709035023601) := by simp only [q11EdgeS005G031082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge10 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge9.trans hBridge8
  have hInt11 : (2035416520639118408289919881755506245709035023601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2903888539747438324459643903336145563982566990169175658748011348236635849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (81195703342185303100805112300064939270548721 : Int) * (9010865848639924297561 : Int) * (2903888539747438324459643903336145563982566990169175658748011348236635849 : Int) = (731643590302396108824792557833940476117358279596370422020951969481 : Int) * 2035416520639118408289919881755506245709035023601 * 1426680244707663430639449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F01LogP2 * (q11EdgeS005G031082F01LogY ^ 2)) = N3.frac (731643590302396108824792557833940476117358279596370422020951969481) (2903888539747438324459643903336145563982566990169175658748011348236635849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2903888539747438324459643903336145563982566990169175658748011348236635849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2903888539747438324459643903336145563982566990169175658748011348236635849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (731643590302396108824792557833940476117358279596370422020951969481 : Int) * 2903888539747438324459643903336145563982566990169175658748011348236635849 = (731643590302396108824792557833940476117358279596370422020951969481 : Int) * 2903888539747438324459643903336145563982566990169175658748011348236635849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F01LogP2 * (q11EdgeS005G031082F01LogY ^ 2)) = q11EdgeS005G031082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F01LogY ^ 2) 2 q11EdgeS005G031082F01LogP2 q11EdgeS005G031082F01LogP3 q11EdgeS005G031082F01LogP2_exact hBridge19
theorem q11EdgeS005G031082F01LogP4_exact : (q11EdgeS005G031082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082F01LogP4 := by
  have hBridge1 : q11EdgeS005G031082F01LogP4 = N3.frac (6592742241232161600166683576585304182304188188459055854215618023161595999982648434735841) (4142920412490654733347288093418248757593006332412487891312457171055829024973286441182870627007201) := by simp only [q11EdgeS005G031082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F01LogP3 = N3.frac (731643590302396108824792557833940476117358279596370422020951969481) (2903888539747438324459643903336145563982566990169175658748011348236635849) := by simp only [q11EdgeS005G031082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge10 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge9.trans hBridge8
  have hInt11 : (2903888539747438324459643903336145563982566990169175658748011348236635849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4142920412490654733347288093418248757593006332412487891312457171055829024973286441182870627007201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (731643590302396108824792557833940476117358279596370422020951969481 : Int) * (9010865848639924297561 : Int) * (4142920412490654733347288093418248757593006332412487891312457171055829024973286441182870627007201 : Int) = (6592742241232161600166683576585304182304188188459055854215618023161595999982648434735841 : Int) * 2903888539747438324459643903336145563982566990169175658748011348236635849 * 1426680244707663430639449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F01LogP3 * (q11EdgeS005G031082F01LogY ^ 2)) = N3.frac (6592742241232161600166683576585304182304188188459055854215618023161595999982648434735841) (4142920412490654733347288093418248757593006332412487891312457171055829024973286441182870627007201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4142920412490654733347288093418248757593006332412487891312457171055829024973286441182870627007201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4142920412490654733347288093418248757593006332412487891312457171055829024973286441182870627007201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6592742241232161600166683576585304182304188188459055854215618023161595999982648434735841 : Int) * 4142920412490654733347288093418248757593006332412487891312457171055829024973286441182870627007201 = (6592742241232161600166683576585304182304188188459055854215618023161595999982648434735841 : Int) * 4142920412490654733347288093418248757593006332412487891312457171055829024973286441182870627007201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F01LogP3 * (q11EdgeS005G031082F01LogY ^ 2)) = q11EdgeS005G031082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F01LogY ^ 2) 3 q11EdgeS005G031082F01LogP3 q11EdgeS005G031082F01LogP4 q11EdgeS005G031082F01LogP3_exact hBridge19
theorem q11EdgeS005G031082F01LogP5_exact : (q11EdgeS005G031082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082F01LogP5 := by
  have hBridge1 : q11EdgeS005G031082F01LogP5 = N3.frac (59406315910404718349880223970783312643277681220607217256003993677638292565524231121832410236244917204515583801) (5910622707896541214661001800249255883506195491459504488425533539295953503980494508269299870289173039119155933928557672249) := by simp only [q11EdgeS005G031082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F01LogP4 = N3.frac (6592742241232161600166683576585304182304188188459055854215618023161595999982648434735841) (4142920412490654733347288093418248757593006332412487891312457171055829024973286441182870627007201) := by simp only [q11EdgeS005G031082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge10 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge9.trans hBridge8
  have hInt11 : (4142920412490654733347288093418248757593006332412487891312457171055829024973286441182870627007201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5910622707896541214661001800249255883506195491459504488425533539295953503980494508269299870289173039119155933928557672249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6592742241232161600166683576585304182304188188459055854215618023161595999982648434735841 : Int) * (9010865848639924297561 : Int) * (5910622707896541214661001800249255883506195491459504488425533539295953503980494508269299870289173039119155933928557672249 : Int) = (59406315910404718349880223970783312643277681220607217256003993677638292565524231121832410236244917204515583801 : Int) * 4142920412490654733347288093418248757593006332412487891312457171055829024973286441182870627007201 * 1426680244707663430639449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F01LogP4 * (q11EdgeS005G031082F01LogY ^ 2)) = N3.frac (59406315910404718349880223970783312643277681220607217256003993677638292565524231121832410236244917204515583801) (5910622707896541214661001800249255883506195491459504488425533539295953503980494508269299870289173039119155933928557672249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5910622707896541214661001800249255883506195491459504488425533539295953503980494508269299870289173039119155933928557672249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5910622707896541214661001800249255883506195491459504488425533539295953503980494508269299870289173039119155933928557672249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (59406315910404718349880223970783312643277681220607217256003993677638292565524231121832410236244917204515583801 : Int) * 5910622707896541214661001800249255883506195491459504488425533539295953503980494508269299870289173039119155933928557672249 = (59406315910404718349880223970783312643277681220607217256003993677638292565524231121832410236244917204515583801 : Int) * 5910622707896541214661001800249255883506195491459504488425533539295953503980494508269299870289173039119155933928557672249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F01LogP4 * (q11EdgeS005G031082F01LogY ^ 2)) = q11EdgeS005G031082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F01LogY ^ 2) 4 q11EdgeS005G031082F01LogP4 q11EdgeS005G031082F01LogP5 q11EdgeS005G031082F01LogP4_exact hBridge19
theorem q11EdgeS005G031082F01LogP6_exact : (q11EdgeS005G031082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082F01LogP6 := by
  have hBridge1 : q11EdgeS005G031082F01LogP6 = N3.frac (535302343230580449416647222670189451058606330021590648118208614161874085339687965875606894743668156333349720160669166989132755409361) (8432568651276509689574110646709153849073380772904406932854957218870831582888980114214918325638165084734425750374370016012716988847225429031950801) := by simp only [q11EdgeS005G031082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F01LogP5 = N3.frac (59406315910404718349880223970783312643277681220607217256003993677638292565524231121832410236244917204515583801) (5910622707896541214661001800249255883506195491459504488425533539295953503980494508269299870289173039119155933928557672249) := by simp only [q11EdgeS005G031082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge10 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge9.trans hBridge8
  have hInt11 : (5910622707896541214661001800249255883506195491459504488425533539295953503980494508269299870289173039119155933928557672249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8432568651276509689574110646709153849073380772904406932854957218870831582888980114214918325638165084734425750374370016012716988847225429031950801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (59406315910404718349880223970783312643277681220607217256003993677638292565524231121832410236244917204515583801 : Int) * (9010865848639924297561 : Int) * (8432568651276509689574110646709153849073380772904406932854957218870831582888980114214918325638165084734425750374370016012716988847225429031950801 : Int) = (535302343230580449416647222670189451058606330021590648118208614161874085339687965875606894743668156333349720160669166989132755409361 : Int) * 5910622707896541214661001800249255883506195491459504488425533539295953503980494508269299870289173039119155933928557672249 * 1426680244707663430639449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F01LogP5 * (q11EdgeS005G031082F01LogY ^ 2)) = N3.frac (535302343230580449416647222670189451058606330021590648118208614161874085339687965875606894743668156333349720160669166989132755409361) (8432568651276509689574110646709153849073380772904406932854957218870831582888980114214918325638165084734425750374370016012716988847225429031950801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8432568651276509689574110646709153849073380772904406932854957218870831582888980114214918325638165084734425750374370016012716988847225429031950801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8432568651276509689574110646709153849073380772904406932854957218870831582888980114214918325638165084734425750374370016012716988847225429031950801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (535302343230580449416647222670189451058606330021590648118208614161874085339687965875606894743668156333349720160669166989132755409361 : Int) * 8432568651276509689574110646709153849073380772904406932854957218870831582888980114214918325638165084734425750374370016012716988847225429031950801 = (535302343230580449416647222670189451058606330021590648118208614161874085339687965875606894743668156333349720160669166989132755409361 : Int) * 8432568651276509689574110646709153849073380772904406932854957218870831582888980114214918325638165084734425750374370016012716988847225429031950801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F01LogP5 * (q11EdgeS005G031082F01LogY ^ 2)) = q11EdgeS005G031082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F01LogY ^ 2) 5 q11EdgeS005G031082F01LogP5 q11EdgeS005G031082F01LogP6 q11EdgeS005G031082F01LogP5_exact hBridge19
def q11EdgeS005G031082F01LogPositive : QI := ⟨((937255826449 : Rat) / 1099511627776), ((468627913225 : Rat) / 549755813888)⟩
theorem q11EdgeS005G031082F01LogPositive_exact : logPos q11EdgeS005G031082F01LogArgument q11EdgeS005G031082F01LogK = q11EdgeS005G031082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082F01LogArgument q11EdgeS005G031082F01LogK q11EdgeS005G031082F01LogDown q11EdgeS005G031082F01LogUp q11EdgeS005G031082F01LogY q11EdgeS005G031082F01LogH0 q11EdgeS005G031082F01LogP6 q11EdgeS005G031082F01LogPositive
    q11EdgeS005G031082F01LogDown_exact q11EdgeS005G031082F01LogUp_exact q11EdgeS005G031082F01LogY_exact q11EdgeS005G031082F01LogH0_exact q11EdgeS005G031082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F01LogDown = N3.frac (644681394469) (549755813888) := by simp only [q11EdgeS005G031082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082F01LogUp = N3.frac (1289362788939) (1099511627776) := by simp only [q11EdgeS005G031082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082F01LogY = N3.frac (94925580581) (1194437208357) := by simp only [q11EdgeS005G031082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082F01LogH0 = N3.frac (2280398830336729544133845432210760118043695344826469050025198856264229854747038468187273108783716854144962089422969720266668) (2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865) := by simp only [q11EdgeS005G031082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082F01LogP6 = N3.frac (535302343230580449416647222670189451058606330021590648118208614161874085339687965875606894743668156333349720160669166989132755409361) (8432568651276509689574110646709153849073380772904406932854957218870831582888980114214918325638165084734425750374370016012716988847225429031950801) := by simp only [q11EdgeS005G031082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (644681394469 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1194437208357 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1194437208357 ≤ (94925580581 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G031082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (94925580581 : Int) * (2280398830336729544133845432210760118043695344826469050025198856264229854747038468187273108783716854144962089422969720266668 : Int) * (2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805 : Int) = (216468182925947367705680740424721282560617874534339569269869534110859187704695925483017798486503093138825422674710239973496622042374108 : Int) * 1194437208357 * 2275589742540168367644485693095963515149885264211909228043830412628942099032490385683680450061331620060875034562494703815865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogH0) = N3.frac (216468182925947367705680740424721282560617874534339569269869534110859187704695925483017798486503093138825422674710239973496622042374108) (2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (216468182925947367705680740424721282560617874534339569269869534110859187704695925483017798486503093138825422674710239973496622042374108 : Int) * (2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805 : Int) = (432936365851894735411361480849442565121235749068679138539739068221718375409391850966035596973006186277650845349420479946993244084748216 : Int) * 1 * 2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogH0)) = N3.frac (432936365851894735411361480849442565121235749068679138539739068221718375409391850966035596973006186277650845349420479946993244084748216) (2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (8432568651276509689574110646709153849073380772904406932854957218870831582888980114214918325638165084734425750374370016012716988847225429031950801 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10072173759109466878105561389116313612404830241628018803701991844496740715641020856681754057598010564306095850010657469568795068369387045017984935704210043957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (94925580581 : Int) * (535302343230580449416647222670189451058606330021590648118208614161874085339687965875606894743668156333349720160669166989132755409361 : Int) * (10072173759109466878105561389116313612404830241628018803701991844496740715641020856681754057598010564306095850010657469568795068369387045017984935704210043957 : Int) = (50813885717532584314503140378428918722999890934021182537741027816991316265888220762120900509269256913545094358765401277909066524917861247218741 : Int) * 1194437208357 * 8432568651276509689574110646709153849073380772904406932854957218870831582888980114214918325638165084734425750374370016012716988847225429031950801 := by decide +kernel
  have hBridge31 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogP6) = N3.frac (50813885717532584314503140378428918722999890934021182537741027816991316265888220762120900509269256913545094358765401277909066524917861247218741) (10072173759109466878105561389116313612404830241628018803701991844496740715641020856681754057598010564306095850010657469568795068369387045017984935704210043957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1194437208357 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (94925580581 : Int) * (94925580581 : Int) * (1426680244707663430639449 : Int) = (9010865848639924297561 : Int) * 1194437208357 * 1194437208357 := by decide +kernel
  have hBridge36 : (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) = N3.frac (9010865848639924297561) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G031082F01LogY ^ 2) = (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogY) := pow_two q11EdgeS005G031082F01LogY
  have hBridge38 : (q11EdgeS005G031082F01LogY ^ 2) = N3.frac (9010865848639924297561) (1426680244707663430639449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1426680244707663430639449 - (9010865848639924297561 : Int) * 1) * (1426680244707663430639449 : Int) = (1417669378859023506341888 : Int) * 1 * 1426680244707663430639449 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G031082F01LogY ^ 2)) = N3.frac (1417669378859023506341888) (1426680244707663430639449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10072173759109466878105561389116313612404830241628018803701991844496740715641020856681754057598010564306095850010657469568795068369387045017984935704210043957 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1426680244707663430639449 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (10008558238473920511677953072257995295675015106052422163881547220007586310898491609696072772587881555515769890862627102769889727531613602121297154471555497984 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1417669378859023506341888 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (50813885717532584314503140378428918722999890934021182537741027816991316265888220762120900509269256913545094358765401277909066524917861247218741 : Int) * 1426680244707663430639449 * (10008558238473920511677953072257995295675015106052422163881547220007586310898491609696072772587881555515769890862627102769889727531613602121297154471555497984 : Int) = (50813885717532584314503140378428918722999890934021182537741027816991316265888220762120900509269256913545094358765401277909066524917861247218741 : Int) * 10072173759109466878105561389116313612404830241628018803701991844496740715641020856681754057598010564306095850010657469568795068369387045017984935704210043957 * (1417669378859023506341888 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogP6) / ((1 : Rat) - (q11EdgeS005G031082F01LogY ^ 2))) = N3.frac (50813885717532584314503140378428918722999890934021182537741027816991316265888220762120900509269256913545094358765401277909066524917861247218741) (10008558238473920511677953072257995295675015106052422163881547220007586310898491609696072772587881555515769890862627102769889727531613602121297154471555497984) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (10008558238473920511677953072257995295675015106052422163881547220007586310898491609696072772587881555515769890862627102769889727531613602121297154471555497984 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5004279119236960255838976536128997647837507553026211081940773610003793155449245804848036386293940777757884945431313551384944863765806801060648577235777748992 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (50813885717532584314503140378428918722999890934021182537741027816991316265888220762120900509269256913545094358765401277909066524917861247218741 : Int) * (5004279119236960255838976536128997647837507553026211081940773610003793155449245804848036386293940777757884945431313551384944863765806801060648577235777748992 : Int) = (50813885717532584314503140378428918722999890934021182537741027816991316265888220762120900509269256913545094358765401277909066524917861247218741 : Int) * 1 * 10008558238473920511677953072257995295675015106052422163881547220007586310898491609696072772587881555515769890862627102769889727531613602121297154471555497984 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogP6) / ((1 : Rat) - (q11EdgeS005G031082F01LogY ^ 2)))) = N3.frac (50813885717532584314503140378428918722999890934021182537741027816991316265888220762120900509269256913545094358765401277909066524917861247218741) (5004279119236960255838976536128997647837507553026211081940773610003793155449245804848036386293940777757884945431313551384944863765806801060648577235777748992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G031082F01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G031082F01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G031082F01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G031082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1289362788939 : Int) * 549755813888 - (644681394469 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G031082F01LogUp - q11EdgeS005G031082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1289362788938 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (644681394469 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1289362788938 : Int) = (1 : Int) * 1099511627776 * (644681394469 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G031082F01LogUp - q11EdgeS005G031082F01LogDown) / q11EdgeS005G031082F01LogDown) = N3.frac (1) (1289362788938) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (5004279119236960255838976536128997647837507553026211081940773610003793155449245804848036386293940777757884945431313551384944863765806801060648577235777748992 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (91745117186010938023714569829031623543687638472147203168914182850069541183236173088880667082055580925561223999574081775390655835706458019445223915989258731520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((432936365851894735411361480849442565121235749068679138539739068221718375409391850966035596973006186277650845349420479946993244084748216 : Int) * 5004279119236960255838976536128997647837507553026211081940773610003793155449245804848036386293940777757884945431313551384944863765806801060648577235777748992 - (50813885717532584314503140378428918722999890934021182537741027816991316265888220762120900509269256913545094358765401277909066524917861247218741 : Int) * 2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805) * (91745117186010938023714569829031623543687638472147203168914182850069541183236173088880667082055580925561223999574081775390655835706458019445223915989258731520 : Int) = (14613348306254748523740617742939253912786070312068409324306441737444951018867904098779773215076978008872095513659227437482752474284159343386125264667888943839 : Int) * 2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805 * 5004279119236960255838976536128997647837507553026211081940773610003793155449245804848036386293940777757884945431313551384944863765806801060648577235777748992 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogP6) / ((1 : Rat) - (q11EdgeS005G031082F01LogY ^ 2))))) = N3.frac (14613348306254748523740617742939253912786070312068409324306441737444951018867904098779773215076978008872095513659227437482752474284159343386125264667888943839) (91745117186010938023714569829031623543687638472147203168914182850069541183236173088880667082055580925561223999574081775390655835706458019445223915989258731520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G031082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (91745117186010938023714569829031623543687638472147203168914182850069541183236173088880667082055580925561223999574081775390655835706458019445223915989258731520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (8749496191598027994510132773307001451843990180220337216273706707961038702319733914268557270246084301525232696492584397830072005816121866173288718794752000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((14613348306254748523740617742939253912786070312068409324306441737444951018867904098779773215076978008872095513659227437482752474284159343386125264667888943839 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 91745117186010938023714569829031623543687638472147203168914182850069541183236173088880667082055580925561223999574081775390655835706458019445223915989258731520) * (8749496191598027994510132773307001451843990180220337216273706707961038702319733914268557270246084301525232696492584397830072005816121866173288718794752000000000000000000000 : Int) = (7458326112163545007157608411834799879982273955778578613968932157207854397375471583093996066395081167424929298025835632133763738736096907170121835612085099430457974211638959 : Int) * 91745117186010938023714569829031623543687638472147203168914182850069541183236173088880667082055580925561223999574081775390655835706458019445223915989258731520 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogP6) / ((1 : Rat) - (q11EdgeS005G031082F01LogY ^ 2))))) + ((q11EdgeS005G031082F01LogK : Rat) * L2.lo)) = N3.frac (7458326112163545007157608411834799879982273955778578613968932157207854397375471583093996066395081167424929298025835632133763738736096907170121835612085099430457974211638959) (8749496191598027994510132773307001451843990180220337216273706707961038702319733914268557270246084301525232696492584397830072005816121866173288718794752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (5004279119236960255838976536128997647837507553026211081940773610003793155449245804848036386293940777757884945431313551384944863765806801060648577235777748992 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (275235351558032814071143709487094870631062915416441609506742548550208623549708519266642001246166742776683671998722245326171967507119374058335671747967776194560 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((432936365851894735411361480849442565121235749068679138539739068221718375409391850966035596973006186277650845349420479946993244084748216 : Int) * 5004279119236960255838976536128997647837507553026211081940773610003793155449245804848036386293940777757884945431313551384944863765806801060648577235777748992 + (50813885717532584314503140378428918722999890934021182537741027816991316265888220762120900509269256913545094358765401277909066524917861247218741 : Int) * 2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805) * (275235351558032814071143709487094870631062915416441609506742548550208623549708519266642001246166742776683671998722245326171967507119374058335671747967776194560 : Int) = (43840044918769835098650781813092357083799838117264757960922067542414004569663581341128567349514767325672306159238172272827721616993048027476116758740860893027 : Int) * 2718049059445503070986037135106568929540753631414124218017759694097648998070559646917457515624514289699523754681462062879419345967183805 * 5004279119236960255838976536128997647837507553026211081940773610003793155449245804848036386293940777757884945431313551384944863765806801060648577235777748992 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogP6) / ((1 : Rat) - (q11EdgeS005G031082F01LogY ^ 2))))) = N3.frac (43840044918769835098650781813092357083799838117264757960922067542414004569663581341128567349514767325672306159238172272827721616993048027476116758740860893027) (275235351558032814071143709487094870631062915416441609506742548550208623549708519266642001246166742776683671998722245326171967507119374058335671747967776194560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (275235351558032814071143709487094870631062915416441609506742548550208623549708519266642001246166742776683671998722245326171967507119374058335671747967776194560 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1289362788938 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (275235351558032814071143709487094870631062915416441609506742548550208623549708519266642001246166742776683671998722245326171967507119374058335671747967776194560 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((43840044918769835098650781813092357083799838117264757960922067542414004569663581341128567349514767325672306159238172272827721616993048027476116758740860893027 : Int) * 1289362788938 + (1 : Int) * 275235351558032814071143709487094870631062915416441609506742548550208623549708519266642001246166742776683671998722245326171967507119374058335671747967776194560) * (275235351558032814071143709487094870631062915416441609506742548550208623549708519266642001246166742776683671998722245326171967507119374058335671747967776194560 : Int) = (43840044918983301280488349732345433124356167205761165095022490888679016717473160617511657100992304006651994349229379115216421163645058115382837013491870562147 : Int) * 275235351558032814071143709487094870631062915416441609506742548550208623549708519266642001246166742776683671998722245326171967507119374058335671747967776194560 * 1289362788938 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogP6) / ((1 : Rat) - (q11EdgeS005G031082F01LogY ^ 2))))) + ((q11EdgeS005G031082F01LogUp - q11EdgeS005G031082F01LogDown) / q11EdgeS005G031082F01LogDown)) = N3.frac (43840044918983301280488349732345433124356167205761165095022490888679016717473160617511657100992304006651994349229379115216421163645058115382837013491870562147) (275235351558032814071143709487094870631062915416441609506742548550208623549708519266642001246166742776683671998722245326171967507119374058335671747967776194560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G031082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (275235351558032814071143709487094870631062915416441609506742548550208623549708519266642001246166742776683671998722245326171967507119374058335671747967776194560 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (26248488574794083983530398319921004355531970540661011648821120123883116106959201742805671810738252904575698089477753193490216017448365598519866156384256000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((43840044918983301280488349732345433124356167205761165095022490888679016717473160617511657100992304006651994349229379115216421163645058115382837013491870562147 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 275235351558032814071143709487094870631062915416441609506742548550208623549708519266642001246166742776683671998722245326171967507119374058335671747967776194560) * (26248488574794083983530398319921004355531970540661011648821120123883116106959201742805671810738252904575698089477753193490216017448365598519866156384256000000000000000000000 : Int) = (22374978336511525801878034953739959503997601207988490815579112888531885075363890227427830377464269390651247951288225389438023643117861637738720264812341257219323415256144883 : Int) * 275235351558032814071143709487094870631062915416441609506742548550208623549708519266642001246166742776683671998722245326171967507119374058335671747967776194560 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogP6) / ((1 : Rat) - (q11EdgeS005G031082F01LogY ^ 2))))) + ((q11EdgeS005G031082F01LogUp - q11EdgeS005G031082F01LogDown) / q11EdgeS005G031082F01LogDown)) + ((q11EdgeS005G031082F01LogK : Rat) * L2.hi)) = N3.frac (22374978336511525801878034953739959503997601207988490815579112888531885075363890227427830377464269390651247951288225389438023643117861637738720264812341257219323415256144883) (26248488574794083983530398319921004355531970540661011648821120123883116106959201742805671810738252904575698089477753193490216017448365598519866156384256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8749496191598027994510132773307001451843990180220337216273706707961038702319733914268557270246084301525232696492584397830072005816121866173288718794752000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (937255826449 : Int) * 8749496191598027994510132773307001451843990180220337216273706707961038702319733914268557270246084301525232696492584397830072005816121866173288718794752000000000000000000000 ≤ (7458326112163545007157608411834799879982273955778578613968932157207854397375471583093996066395081167424929298025835632133763738736096907170121835612085099430457974211638959 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (7458326112163545007157608411834799879982273955778578613968932157207854397375471583093996066395081167424929298025835632133763738736096907170121835612085099430457974211638959 : Int) * 1099511627776 < ((937255826449 : Int)+1) * 8749496191598027994510132773307001451843990180220337216273706707961038702319733914268557270246084301525232696492584397830072005816121866173288718794752000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogP6) / ((1 : Rat) - (q11EdgeS005G031082F01LogY ^ 2))))) + ((q11EdgeS005G031082F01LogK : Rat) * L2.lo))) = N3.frac (937255826449) 1099511627776 := root129_rdn_cert (937255826449 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (26248488574794083983530398319921004355531970540661011648821120123883116106959201742805671810738252904575698089477753193490216017448365598519866156384256000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((937255826450 : Int)-1) * 26248488574794083983530398319921004355531970540661011648821120123883116106959201742805671810738252904575698089477753193490216017448365598519866156384256000000000000000000000 < (22374978336511525801878034953739959503997601207988490815579112888531885075363890227427830377464269390651247951288225389438023643117861637738720264812341257219323415256144883 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (22374978336511525801878034953739959503997601207988490815579112888531885075363890227427830377464269390651247951288225389438023643117861637738720264812341257219323415256144883 : Int) * 1099511627776 ≤ (937255826450 : Int) * 26248488574794083983530398319921004355531970540661011648821120123883116106959201742805671810738252904575698089477753193490216017448365598519866156384256000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogP6) / ((1 : Rat) - (q11EdgeS005G031082F01LogY ^ 2))))) + ((q11EdgeS005G031082F01LogUp - q11EdgeS005G031082F01LogDown) / q11EdgeS005G031082F01LogDown)) + ((q11EdgeS005G031082F01LogK : Rat) * L2.hi))) = N3.frac (937255826450) 1099511627776 := root129_rup_cert (937255826450 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G031082F01LogPositive.lo = N3.frac (937255826449) (1099511627776) := by simp only [q11EdgeS005G031082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G031082F01LogPositive.hi = N3.frac (468627913225) (549755813888) := by simp only [q11EdgeS005G031082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (937255826449 : Int) * 1099511627776 = (937255826449 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogP6) / ((1 : Rat) - (q11EdgeS005G031082F01LogY ^ 2))))) + ((q11EdgeS005G031082F01LogK : Rat) * L2.lo))) = q11EdgeS005G031082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (937255826450 : Int) * 549755813888 = (468627913225 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082F01LogY * q11EdgeS005G031082F01LogP6) / ((1 : Rat) - (q11EdgeS005G031082F01LogY ^ 2))))) + ((q11EdgeS005G031082F01LogUp - q11EdgeS005G031082F01LogDown) / q11EdgeS005G031082F01LogDown)) + ((q11EdgeS005G031082F01LogK : Rat) * L2.hi))) = q11EdgeS005G031082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G031082F01LogValue : QI := ⟨((937255826449 : Rat) / 1099511627776), ((468627913225 : Rat) / 549755813888)⟩
theorem q11EdgeS005G031082F01LogValue_exact : logI q11EdgeS005G031082F01LogArgument = q11EdgeS005G031082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082F01LogArgument q11EdgeS005G031082F01LogK q11EdgeS005G031082F01LogPositive q11EdgeS005G031082F01LogValue q11EdgeS005G031082F01LogK_exact q11EdgeS005G031082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F01LogArgument = N3.frac (486238744958734644392670644128267976621321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 207321460858047141582429878684808025000000 < (486238744958734644392670644128267976621321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082F01LogPositive.lo = N3.frac (937255826449) (1099511627776) := by simp only [q11EdgeS005G031082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082F01LogPositive.hi = N3.frac (468627913225) (549755813888) := by simp only [q11EdgeS005G031082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082F01LogValue.lo = N3.frac (937255826449) (1099511627776) := by simp only [q11EdgeS005G031082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082F01LogValue.hi = N3.frac (468627913225) (549755813888) := by simp only [q11EdgeS005G031082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (937255826449 : Int) * 1099511627776 = (937255826449 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082F01LogPositive.lo = q11EdgeS005G031082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (468627913225 : Int) * 549755813888 = (468627913225 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082F01LogPositive.hi = q11EdgeS005G031082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082F01AtanMagnitude : Rat := ((664532175848743540861 : Rat) / 211271702365625000000)
def q11EdgeS005G031082F01AtanReduced : Rat := ((211271702365625000000 : Rat) / 664532175848743540861)
def q11EdgeS005G031082F01AtanRatio : Rat := ((180554633613756459139 : Rat) / 2869400405760599163444)
def q11EdgeS005G031082F01AtanDown : Rat := ((69185854545 : Rat) / 1099511627776)
def q11EdgeS005G031082F01AtanUp : Rat := ((34592927273 : Rat) / 549755813888)
def q11EdgeS005G031082F01AtanIndex : Nat := 1
theorem q11EdgeS005G031082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082F01AtanArgument = q11EdgeS005G031082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082F01AtanArgument = N3.frac (664532175848743540861) (211271702365625000000) := by simp only [q11EdgeS005G031082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 211271702365625000000 ≤ (664532175848743540861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G031082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G031082F01AtanMagnitude = N3.frac (664532175848743540861) (211271702365625000000) := by simp only [q11EdgeS005G031082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (664532175848743540861 : Int) * 211271702365625000000 = (664532175848743540861 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082F01AtanArgument = q11EdgeS005G031082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G031082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082F01AtanMagnitude = q11EdgeS005G031082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G031082F01AtanMagnitude = N3.frac (664532175848743540861) (211271702365625000000) := by simp only [q11EdgeS005G031082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 211271702365625000000 < (664532175848743540861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G031082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (664532175848743540861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (664532175848743540861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 211271702365625000000 * (664532175848743540861 : Int) = (211271702365625000000 : Int) * 1 * (664532175848743540861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G031082F01AtanMagnitude) = N3.frac (211271702365625000000) (664532175848743540861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G031082F01AtanReduced = N3.frac (211271702365625000000) (664532175848743540861) := by simp only [q11EdgeS005G031082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (664532175848743540861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (664532175848743540861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (211271702365625000000 : Int) * 664532175848743540861 = (211271702365625000000 : Int) * 664532175848743540861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G031082F01AtanMagnitude) = q11EdgeS005G031082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G031082F01AtanIndex_exact : atIdx q11EdgeS005G031082F01AtanReduced = q11EdgeS005G031082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G031082F01AtanReduced = N3.frac (211271702365625000000) (664532175848743540861) := by simp only [q11EdgeS005G031082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (664532175848743540861 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 664532175848743540861 ≤ (211271702365625000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (664532175848743540861 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (211271702365625000000 : Int) * 8 < (3 : Int) * 664532175848743540861 := by decide +kernel
  have hBridge25 : q11EdgeS005G031082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G031082F01AtanIndex]
theorem q11EdgeS005G031082F01AtanRatio_exact : (q11EdgeS005G031082F01AtanReduced - (q11EdgeS005G031082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082F01AtanReduced * ((q11EdgeS005G031082F01AtanIndex : Rat) / 4)) = q11EdgeS005G031082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G031082F01AtanReduced = N3.frac (211271702365625000000) (664532175848743540861) := by simp only [q11EdgeS005G031082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G031082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G031082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G031082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (664532175848743540861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2658128703394974163444 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((211271702365625000000 : Int) * 4 - (1 : Int) * 664532175848743540861) * (2658128703394974163444 : Int) = (180554633613756459139 : Int) * 664532175848743540861 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082F01AtanReduced - ((q11EdgeS005G031082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (180554633613756459139) (2658128703394974163444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (664532175848743540861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (664532175848743540861 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (211271702365625000000 : Int) * (1 : Int) * (664532175848743540861 : Int) = (52817925591406250000 : Int) * 664532175848743540861 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082F01AtanReduced * ((q11EdgeS005G031082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (52817925591406250000) (664532175848743540861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (664532175848743540861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (664532175848743540861 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 664532175848743540861 + (52817925591406250000 : Int) * 1) * (664532175848743540861 : Int) = (717350101440149790861 : Int) * 1 * 664532175848743540861 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082F01AtanReduced * ((q11EdgeS005G031082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (717350101440149790861) (664532175848743540861) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2658128703394974163444 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (664532175848743540861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2869400405760599163444 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (717350101440149790861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (180554633613756459139 : Int) * 664532175848743540861 * (2869400405760599163444 : Int) = (180554633613756459139 : Int) * 2658128703394974163444 * (717350101440149790861 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082F01AtanReduced - ((q11EdgeS005G031082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082F01AtanReduced * ((q11EdgeS005G031082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (180554633613756459139) (2869400405760599163444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082F01AtanRatio = N3.frac (180554633613756459139) (2869400405760599163444) := by simp only [q11EdgeS005G031082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2869400405760599163444 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2869400405760599163444 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (180554633613756459139 : Int) * 2869400405760599163444 = (180554633613756459139 : Int) * 2869400405760599163444 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082F01AtanReduced - ((q11EdgeS005G031082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082F01AtanReduced * ((q11EdgeS005G031082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082F01AtanDown_exact : rdn q11EdgeS005G031082F01AtanRatio = q11EdgeS005G031082F01AtanDown := by
  have hBridge1 : q11EdgeS005G031082F01AtanRatio = N3.frac (180554633613756459139) (2869400405760599163444) := by simp only [q11EdgeS005G031082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2869400405760599163444 : Nat) := by decide +kernel
  have hInt3 : (69185854545 : Int) * 2869400405760599163444 ≤ (180554633613756459139 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (180554633613756459139 : Int) * 1099511627776 < ((69185854545 : Int)+1) * 2869400405760599163444 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082F01AtanRatio) = N3.frac (69185854545) 1099511627776 := root129_rdn_cert (69185854545 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (69185854545 : Int) * 1099511627776 = (69185854545 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082F01AtanRatio) = q11EdgeS005G031082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082F01AtanUp_exact : rup q11EdgeS005G031082F01AtanRatio = q11EdgeS005G031082F01AtanUp := by
  have hBridge1 : q11EdgeS005G031082F01AtanRatio = N3.frac (180554633613756459139) (2869400405760599163444) := by simp only [q11EdgeS005G031082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2869400405760599163444 : Nat) := by decide +kernel
  have hInt3 : ((69185854546 : Int)-1) * 2869400405760599163444 < (180554633613756459139 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (180554633613756459139 : Int) * 1099511627776 ≤ (69185854546 : Int) * 2869400405760599163444 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082F01AtanRatio) = N3.frac (69185854546) 1099511627776 := root129_rup_cert (69185854546 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082F01AtanUp = N3.frac (34592927273) (549755813888) := by simp only [q11EdgeS005G031082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (69185854546 : Int) * 549755813888 = (34592927273 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082F01AtanRatio) = q11EdgeS005G031082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082F01AtanH0 : Rat := ((198571438799736276357090270518972739735113460817542097620200546909416326352290004100939827780842400171758932866776242781977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G031082F01AtanH1 : Rat := ((164081374508039063782158913431538913586872396817730445689010175744403471378616165402677141157019797 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G031082F01AtanH2 : Rat := ((135663639129478521193307003737122146190037873767855857607894589864988098877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G031082F01AtanH3 : Rat := ((16027169586932709179789991868273722783341537587911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G031082F01AtanH4 : Rat := ((13255103873538823847354711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G031082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082F01AtanP1 : Rat := ((4786682469121897157025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G031082F01AtanP2 : Rat := ((22912329060198901930119874306340777506850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G031082F01AtanP3 : Rat := ((109674043839206277295214601636953333127264698798106283648844390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G031082F01AtanP4 : Rat := ((524974822962835096547190932683243688828207402150272037638796887144257827768806062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G031082F01AtanP5 : Rat := ((2512887781806574333609233554173635663812817085092172302095716247163713552581270166558085709998075541025390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G031082F01AtanP6 : Rat := ((12028395892044140388157755680010803091508991749341313481998020234003935895038834505817418621814085093538971615236636995527587890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G031082F01AtanH6_exact : hsum (-q11EdgeS005G031082F01AtanDown ^ 2) 6 0 = q11EdgeS005G031082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge8 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (-4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082F01AtanH5_exact : hsum (-q11EdgeS005G031082F01AtanDown ^ 2) 5 1 = q11EdgeS005G031082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge8 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (-4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4786682469121897157025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH6)) = q11EdgeS005G031082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F01AtanDown ^ 2) 5 0 q11EdgeS005G031082F01AtanH6 q11EdgeS005G031082F01AtanH5 q11EdgeS005G031082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1c1c5b6c4dd3af67 : q11EdgeS005G031082F01AtanH4 = N3.frac (13255103873538823847354711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanH4_exact : hsum (-q11EdgeS005G031082F01AtanDown ^ 2) 4 2 = q11EdgeS005G031082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge8 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (-4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F01AtanH4 = N3.frac (13255103873538823847354711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1c1c5b6c4dd3af67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4786682469121897157025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4786682469121897157025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH5) = N3.frac (-4786682469121897157025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4786682469121897157025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13255103873538823847354711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH5)) = N3.frac (13255103873538823847354711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13255103873538823847354711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13255103873538823847354711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH5)) = q11EdgeS005G031082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F01AtanDown ^ 2) 4 1 q11EdgeS005G031082F01AtanH5 q11EdgeS005G031082F01AtanH4 q11EdgeS005G031082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78085d455ff17389 : q11EdgeS005G031082F01AtanH3 = N3.frac (16027169586932709179789991868273722783341537587911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanH3_exact : hsum (-q11EdgeS005G031082F01AtanDown ^ 2) 3 3 = q11EdgeS005G031082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge8 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (-4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F01AtanH3 = N3.frac (16027169586932709179789991868273722783341537587911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78085d455ff17389
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F01AtanH4 = N3.frac (13255103873538823847354711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1c1c5b6c4dd3af67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4786682469121897157025 : Int) * (13255103873538823847354711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7049774815317560064363041657912918981960054975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH4) = N3.frac (-7049774815317560064363041657912918981960054975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7049774815317560064363041657912918981960054975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16027169586932709179789991868273722783341537587911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH4)) = N3.frac (16027169586932709179789991868273722783341537587911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16027169586932709179789991868273722783341537587911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16027169586932709179789991868273722783341537587911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH4)) = q11EdgeS005G031082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F01AtanDown ^ 2) 3 2 q11EdgeS005G031082F01AtanH4 q11EdgeS005G031082F01AtanH3 q11EdgeS005G031082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f094710a95c0f57f : q11EdgeS005G031082F01AtanH2 = N3.frac (135663639129478521193307003737122146190037873767855857607894589864988098877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanH2_exact : hsum (-q11EdgeS005G031082F01AtanDown ^ 2) 2 4 = q11EdgeS005G031082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge8 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (-4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F01AtanH2 = N3.frac (135663639129478521193307003737122146190037873767855857607894589864988098877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f094710a95c0f57f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F01AtanH3 = N3.frac (16027169586932709179789991868273722783341537587911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78085d455ff17389
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4786682469121897157025 : Int) * (16027169586932709179789991868273722783341537587911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-76716971691414436921380764016515905735677258313360433493817526908724775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH3) = N3.frac (-76716971691414436921380764016515905735677258313360433493817526908724775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-76716971691414436921380764016515905735677258313360433493817526908724775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135663639129478521193307003737122146190037873767855857607894589864988098877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH3)) = N3.frac (135663639129478521193307003737122146190037873767855857607894589864988098877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135663639129478521193307003737122146190037873767855857607894589864988098877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135663639129478521193307003737122146190037873767855857607894589864988098877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH3)) = q11EdgeS005G031082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F01AtanDown ^ 2) 2 3 q11EdgeS005G031082F01AtanH3 q11EdgeS005G031082F01AtanH2 q11EdgeS005G031082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c271cee555085ff2 : q11EdgeS005G031082F01AtanH1 = N3.frac (164081374508039063782158913431538913586872396817730445689010175744403471378616165402677141157019797) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanH1_exact : hsum (-q11EdgeS005G031082F01AtanDown ^ 2) 1 5 = q11EdgeS005G031082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge8 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (-4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F01AtanH1 = N3.frac (164081374508039063782158913431538913586872396817730445689010175744403471378616165402677141157019797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c271cee555085ff2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F01AtanH2 = N3.frac (135663639129478521193307003737122146190037873767855857607894589864988098877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f094710a95c0f57f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4786682469121897157025 : Int) * (135663639129478521193307003737122146190037873767855857607894589864988098877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-129875752623670854085919314505533079178617134577272532304009352635815835497718983030313179032185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH2) = N3.frac (-129875752623670854085919314505533079178617134577272532304009352635815835497718983030313179032185) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-129875752623670854085919314505533079178617134577272532304009352635815835497718983030313179032185 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164081374508039063782158913431538913586872396817730445689010175744403471378616165402677141157019797 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH2)) = N3.frac (164081374508039063782158913431538913586872396817730445689010175744403471378616165402677141157019797) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164081374508039063782158913431538913586872396817730445689010175744403471378616165402677141157019797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164081374508039063782158913431538913586872396817730445689010175744403471378616165402677141157019797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH2)) = q11EdgeS005G031082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F01AtanDown ^ 2) 1 4 q11EdgeS005G031082F01AtanH2 q11EdgeS005G031082F01AtanH1 q11EdgeS005G031082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_033e70d28493dff8 : q11EdgeS005G031082F01AtanH0 = N3.frac (198571438799736276357090270518972739735113460817542097620200546909416326352290004100939827780842400171758932866776242781977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanH0_exact : hsum (-q11EdgeS005G031082F01AtanDown ^ 2) 0 6 = q11EdgeS005G031082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge8 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (-4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F01AtanH0 = N3.frac (198571438799736276357090270518972739735113460817542097620200546909416326352290004100939827780842400171758932866776242781977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_033e70d28493dff8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F01AtanH1 = N3.frac (164081374508039063782158913431538913586872396817730445689010175744403471378616165402677141157019797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c271cee555085ff2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4786682469121897157025 : Int) * (164081374508039063782158913431538913586872396817730445689010175744403471378616165402677141157019797 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-261801812955685046415505725259174588273885230308112867760223544213540543006767885542864421728212848805611375125314207975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH1) = N3.frac (-261801812955685046415505725259174588273885230308112867760223544213540543006767885542864421728212848805611375125314207975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-261801812955685046415505725259174588273885230308112867760223544213540543006767885542864421728212848805611375125314207975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198571438799736276357090270518972739735113460817542097620200546909416326352290004100939827780842400171758932866776242781977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH1)) = N3.frac (198571438799736276357090270518972739735113460817542097620200546909416326352290004100939827780842400171758932866776242781977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198571438799736276357090270518972739735113460817542097620200546909416326352290004100939827780842400171758932866776242781977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198571438799736276357090270518972739735113460817542097620200546909416326352290004100939827780842400171758932866776242781977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082F01AtanDown ^ 2)) * q11EdgeS005G031082F01AtanH1)) = q11EdgeS005G031082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F01AtanDown ^ 2) 0 5 q11EdgeS005G031082F01AtanH1 q11EdgeS005G031082F01AtanH0 q11EdgeS005G031082F01AtanH1_exact hBridge33
theorem q11EdgeS005G031082F01AtanP0_exact : (q11EdgeS005G031082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G031082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_744f9f6adfc870d1 : q11EdgeS005G031082F01AtanP1 = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanP1_exact : (q11EdgeS005G031082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G031082F01AtanP1 = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_744f9f6adfc870d1
  have hBridge2 : q11EdgeS005G031082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge10 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4786682469121897157025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F01AtanP0 * (q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4786682469121897157025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4786682469121897157025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F01AtanP0 * (q11EdgeS005G031082F01AtanDown ^ 2)) = q11EdgeS005G031082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F01AtanDown ^ 2) 0 q11EdgeS005G031082F01AtanP0 q11EdgeS005G031082F01AtanP1 q11EdgeS005G031082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ef60305476697027 : q11EdgeS005G031082F01AtanP2 = N3.frac (22912329060198901930119874306340777506850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanP2_exact : (q11EdgeS005G031082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G031082F01AtanP2 = N3.frac (22912329060198901930119874306340777506850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef60305476697027
  have hBridge2 : q11EdgeS005G031082F01AtanP1 = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_744f9f6adfc870d1
  have hBridge3 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge10 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4786682469121897157025 : Int) * (4786682469121897157025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22912329060198901930119874306340777506850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F01AtanP1 * (q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (22912329060198901930119874306340777506850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22912329060198901930119874306340777506850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22912329060198901930119874306340777506850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F01AtanP1 * (q11EdgeS005G031082F01AtanDown ^ 2)) = q11EdgeS005G031082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F01AtanDown ^ 2) 1 q11EdgeS005G031082F01AtanP1 q11EdgeS005G031082F01AtanP2 q11EdgeS005G031082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4d569b7f0664a832 : q11EdgeS005G031082F01AtanP3 = N3.frac (109674043839206277295214601636953333127264698798106283648844390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanP3_exact : (q11EdgeS005G031082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G031082F01AtanP3 = N3.frac (109674043839206277295214601636953333127264698798106283648844390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d569b7f0664a832
  have hBridge2 : q11EdgeS005G031082F01AtanP2 = N3.frac (22912329060198901930119874306340777506850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef60305476697027
  have hBridge3 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge10 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22912329060198901930119874306340777506850625 : Int) * (4786682469121897157025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (109674043839206277295214601636953333127264698798106283648844390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F01AtanP2 * (q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (109674043839206277295214601636953333127264698798106283648844390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109674043839206277295214601636953333127264698798106283648844390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (109674043839206277295214601636953333127264698798106283648844390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F01AtanP2 * (q11EdgeS005G031082F01AtanDown ^ 2)) = q11EdgeS005G031082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F01AtanDown ^ 2) 2 q11EdgeS005G031082F01AtanP2 q11EdgeS005G031082F01AtanP3 q11EdgeS005G031082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c25e88d4376cadb7 : q11EdgeS005G031082F01AtanP4 = N3.frac (524974822962835096547190932683243688828207402150272037638796887144257827768806062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanP4_exact : (q11EdgeS005G031082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G031082F01AtanP4 = N3.frac (524974822962835096547190932683243688828207402150272037638796887144257827768806062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c25e88d4376cadb7
  have hBridge2 : q11EdgeS005G031082F01AtanP3 = N3.frac (109674043839206277295214601636953333127264698798106283648844390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d569b7f0664a832
  have hBridge3 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge10 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109674043839206277295214601636953333127264698798106283648844390625 : Int) * (4786682469121897157025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (524974822962835096547190932683243688828207402150272037638796887144257827768806062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F01AtanP3 * (q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (524974822962835096547190932683243688828207402150272037638796887144257827768806062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (524974822962835096547190932683243688828207402150272037638796887144257827768806062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (524974822962835096547190932683243688828207402150272037638796887144257827768806062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F01AtanP3 * (q11EdgeS005G031082F01AtanDown ^ 2)) = q11EdgeS005G031082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F01AtanDown ^ 2) 3 q11EdgeS005G031082F01AtanP3 q11EdgeS005G031082F01AtanP4 q11EdgeS005G031082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4ab18b24cf7438c5 : q11EdgeS005G031082F01AtanP5 = N3.frac (2512887781806574333609233554173635663812817085092172302095716247163713552581270166558085709998075541025390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanP5_exact : (q11EdgeS005G031082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G031082F01AtanP5 = N3.frac (2512887781806574333609233554173635663812817085092172302095716247163713552581270166558085709998075541025390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ab18b24cf7438c5
  have hBridge2 : q11EdgeS005G031082F01AtanP4 = N3.frac (524974822962835096547190932683243688828207402150272037638796887144257827768806062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c25e88d4376cadb7
  have hBridge3 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge10 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (524974822962835096547190932683243688828207402150272037638796887144257827768806062890625 : Int) * (4786682469121897157025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2512887781806574333609233554173635663812817085092172302095716247163713552581270166558085709998075541025390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F01AtanP4 * (q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (2512887781806574333609233554173635663812817085092172302095716247163713552581270166558085709998075541025390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2512887781806574333609233554173635663812817085092172302095716247163713552581270166558085709998075541025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2512887781806574333609233554173635663812817085092172302095716247163713552581270166558085709998075541025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F01AtanP4 * (q11EdgeS005G031082F01AtanDown ^ 2)) = q11EdgeS005G031082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F01AtanDown ^ 2) 4 q11EdgeS005G031082F01AtanP4 q11EdgeS005G031082F01AtanP5 q11EdgeS005G031082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_29d67b251e6e4c79 : q11EdgeS005G031082F01AtanP6 = N3.frac (12028395892044140388157755680010803091508991749341313481998020234003935895038834505817418621814085093538971615236636995527587890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanP6_exact : (q11EdgeS005G031082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G031082F01AtanP6 = N3.frac (12028395892044140388157755680010803091508991749341313481998020234003935895038834505817418621814085093538971615236636995527587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_29d67b251e6e4c79
  have hBridge2 : q11EdgeS005G031082F01AtanP5 = N3.frac (2512887781806574333609233554173635663812817085092172302095716247163713552581270166558085709998075541025390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ab18b24cf7438c5
  have hBridge3 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69185854545 : Int) * (69185854545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4786682469121897157025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F01AtanDown ^ 2) = (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanDown) := pow_two q11EdgeS005G031082F01AtanDown
  have hBridge10 : (q11EdgeS005G031082F01AtanDown ^ 2) = N3.frac (4786682469121897157025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2512887781806574333609233554173635663812817085092172302095716247163713552581270166558085709998075541025390625 : Int) * (4786682469121897157025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12028395892044140388157755680010803091508991749341313481998020234003935895038834505817418621814085093538971615236636995527587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F01AtanP5 * (q11EdgeS005G031082F01AtanDown ^ 2)) = N3.frac (12028395892044140388157755680010803091508991749341313481998020234003935895038834505817418621814085093538971615236636995527587890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12028395892044140388157755680010803091508991749341313481998020234003935895038834505817418621814085093538971615236636995527587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12028395892044140388157755680010803091508991749341313481998020234003935895038834505817418621814085093538971615236636995527587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F01AtanP5 * (q11EdgeS005G031082F01AtanDown ^ 2)) = q11EdgeS005G031082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F01AtanDown ^ 2) 5 q11EdgeS005G031082F01AtanP5 q11EdgeS005G031082F01AtanP6 q11EdgeS005G031082F01AtanP5_exact hBridge19
def q11EdgeS005G031082F01AtanSeries : QI := ⟨((215912157696055323711084233440081578727352349699414691914808129558241167692691185259953936290499130369937882729587028781700880642427636747240498581005151085795 : Rat) / (1001 * 2 ^ 520)), ((215912157699180322167957225546473178209293357766216993193339636028366159022701781086040977592063008633980127008080933871114865611379611011672211819228095208221 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G031082F01AtanShifted : QI := ⟨((504311322632014224865366362102287948928503880911076335812777002046155284180566307123143606316803459213309106739888669248324532602011125415865089938277454231267025647737083711 : Rat) / (477313995361328125 * 2 ^ 520)), ((504311322633504340252207494535312517394040900052599113317229808140119117057160113270114245559044809374011300228389274401859545122159806390504444810127782906957860934029830337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G031082F01AtanPositive : QI := ⟨((2069174563862106429744789019671953977820340523717614948670301561490171677852251181464175304185387118568952791549149958310388145484477093099173752076384988664540463480653059903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2069174563863596545139821812101238641315585550075448793053176514304358280364526924259806518253131166803250368443696138617193251931654993151513673132741395536347253407238219969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G031082F01AtanValue : QI := ⟨((347164294829 : Rat) / 274877906944), ((694328589659 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_46362bf195c30d84 : q11EdgeS005G031082F01AtanSeries.lo = N3.frac (215912157696055323711084233440081578727352349699414691914808129558241167692691185259953936290499130369937882729587028781700880642427636747240498581005151085795) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0edf2413587f859d : q11EdgeS005G031082F01AtanSeries.hi = N3.frac (215912157699180322167957225546473178209293357766216993193339636028366159022701781086040977592063008633980127008080933871114865611379611011672211819228095208221) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanSeries_exact : atser q11EdgeS005G031082F01AtanRatio = q11EdgeS005G031082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082F01AtanRatio q11EdgeS005G031082F01AtanDown q11EdgeS005G031082F01AtanUp q11EdgeS005G031082F01AtanH0 q11EdgeS005G031082F01AtanP6 q11EdgeS005G031082F01AtanSeries
    q11EdgeS005G031082F01AtanDown_exact q11EdgeS005G031082F01AtanUp_exact q11EdgeS005G031082F01AtanH0_exact q11EdgeS005G031082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F01AtanDown = N3.frac (69185854545) (1099511627776) := by simp only [q11EdgeS005G031082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082F01AtanUp = N3.frac (34592927273) (549755813888) := by simp only [q11EdgeS005G031082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082F01AtanH0 = N3.frac (198571438799736276357090270518972739735113460817542097620200546909416326352290004100939827780842400171758932866776242781977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_033e70d28493dff8
  have hBridge7 : q11EdgeS005G031082F01AtanP6 = N3.frac (12028395892044140388157755680010803091508991749341313481998020234003935895038834505817418621814085093538971615236636995527587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_29d67b251e6e4c79
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (69185854545 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G031082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (69185854545 : Int) * (198571438799736276357090270518972739735113460817542097620200546909416326352290004100939827780842400171758932866776242781977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (13738334681589923400401569935560349634133701729194024350365385692204327245857786651385076422642712435851996546125200996175466869535465 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanH0) = N3.frac (13738334681589923400401569935560349634133701729194024350365385692204327245857786651385076422642712435851996546125200996175466869535465) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (69185854545 : Int) * (12028395892044140388157755680010803091508991749341313481998020234003935895038834505817418621814085093538971615236636995527587890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (832194848596641419614642324990874986717777427729533214124762503887763171791661191245810881096203655313840009460645672927537511335484619140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanP6) = N3.frac (832194848596641419614642324990874986717777427729533214124762503887763171791661191245810881096203655313840009460645672927537511335484619140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (832194848596641419614642324990874986717777427729533214124762503887763171791661191245810881096203655313840009460645672927537511335484619140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (832194848596641419614642324990874986717777427729533214124762503887763171791661191245810881096203655313840009460645672927537511335484619140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanP6) / (13 : Rat)) = N3.frac (832194848596641419614642324990874986717777427729533214124762503887763171791661191245810881096203655313840009460645672927537511335484619140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((13738334681589923400401569935560349634133701729194024350365385692204327245857786651385076422642712435851996546125200996175466869535465 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (832194848596641419614642324990874986717777427729533214124762503887763171791661191245810881096203655313840009460645672927537511335484619140625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (215912157696055323711084233440081578727352349699414691914808129558241167692691185259953936290499130369937882729587028781700880642427636747240498581005151085795 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanH0) - ((q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanP6) / (13 : Rat))) = N3.frac (215912157696055323711084233440081578727352349699414691914808129558241167692691185259953936290499130369937882729587028781700880642427636747240498581005151085795) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((13738334681589923400401569935560349634133701729194024350365385692204327245857786651385076422642712435851996546125200996175466869535465 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (832194848596641419614642324990874986717777427729533214124762503887763171791661191245810881096203655313840009460645672927537511335484619140625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (215912157696055451869090917322860199382270398294162646452531999906356142906116783975482392206322582224813571544949947113062337581861267588017244245636498742045 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanH0) + ((q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanP6) / (13 : Rat))) = N3.frac (215912157696055451869090917322860199382270398294162646452531999906356142906116783975482392206322582224813571544949947113062337581861267588017244245636498742045) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((34592927273 : Int) * 1099511627776 - (69185854545 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082F01AtanUp - q11EdgeS005G031082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((215912157696055451869090917322860199382270398294162646452531999906356142906116783975482392206322582224813571544949947113062337581861267588017244245636498742045 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (215912157699180322167957225546473178209293357766216993193339636028366159022701781086040977592063008633980127008080933871114865611379611011672211819228095208221 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanH0) + ((q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G031082F01AtanUp - q11EdgeS005G031082F01AtanDown)) = N3.frac (215912157699180322167957225546473178209293357766216993193339636028366159022701781086040977592063008633980127008080933871114865611379611011672211819228095208221) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G031082F01AtanSeries.lo = N3.frac (215912157696055323711084233440081578727352349699414691914808129558241167692691185259953936290499130369937882729587028781700880642427636747240498581005151085795) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46362bf195c30d84
  have hBridge52 : q11EdgeS005G031082F01AtanSeries.hi = N3.frac (215912157699180322167957225546473178209293357766216993193339636028366159022701781086040977592063008633980127008080933871114865611379611011672211819228095208221) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0edf2413587f859d
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (215912157696055323711084233440081578727352349699414691914808129558241167692691185259953936290499130369937882729587028781700880642427636747240498581005151085795 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (215912157696055323711084233440081578727352349699414691914808129558241167692691185259953936290499130369937882729587028781700880642427636747240498581005151085795 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanH0) - ((q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanP6) / (13 : Rat))) = q11EdgeS005G031082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (215912157699180322167957225546473178209293357766216993193339636028366159022701781086040977592063008633980127008080933871114865611379611011672211819228095208221 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (215912157699180322167957225546473178209293357766216993193339636028366159022701781086040977592063008633980127008080933871114865611379611011672211819228095208221 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanH0) + ((q11EdgeS005G031082F01AtanDown * q11EdgeS005G031082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G031082F01AtanUp - q11EdgeS005G031082F01AtanDown)) = q11EdgeS005G031082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_78d03c30fa854c2d : q11EdgeS005G031082F01AtanShifted.lo = N3.frac (504311322632014224865366362102287948928503880911076335812777002046155284180566307123143606316803459213309106739888669248324532602011125415865089938277454231267025647737083711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf5e5169e3a5ecf5 : q11EdgeS005G031082F01AtanShifted.hi = N3.frac (504311322633504340252207494535312517394040900052599113317229808140119117057160113270114245559044809374011300228389274401859545122159806390504444810127782906957860934029830337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanShifted_exact : atanS q11EdgeS005G031082F01AtanReduced = q11EdgeS005G031082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082F01AtanReduced q11EdgeS005G031082F01AtanRatio q11EdgeS005G031082F01AtanIndex q11EdgeS005G031082F01AtanSeries q11EdgeS005G031082F01AtanShifted
    q11EdgeS005G031082F01AtanIndex_exact q11EdgeS005G031082F01AtanRatio_exact q11EdgeS005G031082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082F01AtanSeries.lo = N3.frac (215912157696055323711084233440081578727352349699414691914808129558241167692691185259953936290499130369937882729587028781700880642427636747240498581005151085795) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46362bf195c30d84
  have hBridge9 : q11EdgeS005G031082F01AtanSeries.hi = N3.frac (215912157699180322167957225546473178209293357766216993193339636028366159022701781086040977592063008633980127008080933871114865611379611011672211819228095208221) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0edf2413587f859d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (215912157696055323711084233440081578727352349699414691914808129558241167692691185259953936290499130369937882729587028781700880642427636747240498581005151085795 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (504311322632014224865366362102287948928503880911076335812777002046155284180566307123143606316803459213309106739888669248324532602011125415865089938277454231267025647737083711 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G031082F01AtanSeries.lo) = N3.frac (504311322632014224865366362102287948928503880911076335812777002046155284180566307123143606316803459213309106739888669248324532602011125415865089938277454231267025647737083711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (215912157699180322167957225546473178209293357766216993193339636028366159022701781086040977592063008633980127008080933871114865611379611011672211819228095208221 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (504311322633504340252207494535312517394040900052599113317229808140119117057160113270114245559044809374011300228389274401859545122159806390504444810127782906957860934029830337 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G031082F01AtanSeries.hi) = N3.frac (504311322633504340252207494535312517394040900052599113317229808140119117057160113270114245559044809374011300228389274401859545122159806390504444810127782906957860934029830337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082F01AtanShifted.lo = N3.frac (504311322632014224865366362102287948928503880911076335812777002046155284180566307123143606316803459213309106739888669248324532602011125415865089938277454231267025647737083711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78d03c30fa854c2d
  have hBridge21 : q11EdgeS005G031082F01AtanShifted.hi = N3.frac (504311322633504340252207494535312517394040900052599113317229808140119117057160113270114245559044809374011300228389274401859545122159806390504444810127782906957860934029830337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf5e5169e3a5ecf5
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (504311322632014224865366362102287948928503880911076335812777002046155284180566307123143606316803459213309106739888669248324532602011125415865089938277454231267025647737083711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (504311322632014224865366362102287948928503880911076335812777002046155284180566307123143606316803459213309106739888669248324532602011125415865089938277454231267025647737083711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G031082F01AtanSeries.lo) = q11EdgeS005G031082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (504311322633504340252207494535312517394040900052599113317229808140119117057160113270114245559044809374011300228389274401859545122159806390504444810127782906957860934029830337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (504311322633504340252207494535312517394040900052599113317229808140119117057160113270114245559044809374011300228389274401859545122159806390504444810127782906957860934029830337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G031082F01AtanSeries.hi) = q11EdgeS005G031082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5eac5ee48b16f49f : q11EdgeS005G031082F01AtanPositive.lo = N3.frac (2069174563862106429744789019671953977820340523717614948670301561490171677852251181464175304185387118568952791549149958310388145484477093099173752076384988664540463480653059903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_843677fe0c7c5902 : q11EdgeS005G031082F01AtanPositive.hi = N3.frac (2069174563863596545139821812101238641315585550075448793053176514304358280364526924259806518253131166803250368443696138617193251931654993151513673132741395536347253407238219969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F01AtanPositive_exact : atanP q11EdgeS005G031082F01AtanMagnitude = q11EdgeS005G031082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082F01AtanMagnitude q11EdgeS005G031082F01AtanReduced q11EdgeS005G031082F01AtanShifted q11EdgeS005G031082F01AtanPositive
    q11EdgeS005G031082F01AtanReduced_exact q11EdgeS005G031082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F01AtanMagnitude = N3.frac (664532175848743540861) (211271702365625000000) := by simp only [q11EdgeS005G031082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 211271702365625000000 < (664532175848743540861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G031082F01AtanShifted.lo = N3.frac (504311322632014224865366362102287948928503880911076335812777002046155284180566307123143606316803459213309106739888669248324532602011125415865089938277454231267025647737083711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78d03c30fa854c2d
  have hBridge24 : q11EdgeS005G031082F01AtanShifted.hi = N3.frac (504311322633504340252207494535312517394040900052599113317229808140119117057160113270114245559044809374011300228389274401859545122159806390504444810127782906957860934029830337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf5e5169e3a5ecf5
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (504311322633504340252207494535312517394040900052599113317229808140119117057160113270114245559044809374011300228389274401859545122159806390504444810127782906957860934029830337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2069174563862106429744789019671953977820340523717614948670301561490171677852251181464175304185387118568952791549149958310388145484477093099173752076384988664540463480653059903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082F01AtanShifted.hi) = N3.frac (2069174563862106429744789019671953977820340523717614948670301561490171677852251181464175304185387118568952791549149958310388145484477093099173752076384988664540463480653059903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (504311322632014224865366362102287948928503880911076335812777002046155284180566307123143606316803459213309106739888669248324532602011125415865089938277454231267025647737083711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2069174563863596545139821812101238641315585550075448793053176514304358280364526924259806518253131166803250368443696138617193251931654993151513673132741395536347253407238219969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082F01AtanShifted.lo) = N3.frac (2069174563863596545139821812101238641315585550075448793053176514304358280364526924259806518253131166803250368443696138617193251931654993151513673132741395536347253407238219969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082F01AtanPositive.lo = N3.frac (2069174563862106429744789019671953977820340523717614948670301561490171677852251181464175304185387118568952791549149958310388145484477093099173752076384988664540463480653059903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5eac5ee48b16f49f
  have hBridge46 : q11EdgeS005G031082F01AtanPositive.hi = N3.frac (2069174563863596545139821812101238641315585550075448793053176514304358280364526924259806518253131166803250368443696138617193251931654993151513673132741395536347253407238219969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_843677fe0c7c5902
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2069174563862106429744789019671953977820340523717614948670301561490171677852251181464175304185387118568952791549149958310388145484477093099173752076384988664540463480653059903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2069174563862106429744789019671953977820340523717614948670301561490171677852251181464175304185387118568952791549149958310388145484477093099173752076384988664540463480653059903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082F01AtanShifted.hi) = q11EdgeS005G031082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2069174563863596545139821812101238641315585550075448793053176514304358280364526924259806518253131166803250368443696138617193251931654993151513673132741395536347253407238219969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2069174563863596545139821812101238641315585550075448793053176514304358280364526924259806518253131166803250368443696138617193251931654993151513673132741395536347253407238219969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082F01AtanShifted.lo) = q11EdgeS005G031082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082F01AtanValue_exact : atanI q11EdgeS005G031082F01AtanArgument = q11EdgeS005G031082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082F01AtanArgument q11EdgeS005G031082F01AtanMagnitude q11EdgeS005G031082F01AtanPositive q11EdgeS005G031082F01AtanValue
    q11EdgeS005G031082F01AtanMagnitude_exact q11EdgeS005G031082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F01AtanArgument = N3.frac (664532175848743540861) (211271702365625000000) := by simp only [q11EdgeS005G031082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211271702365625000000 ≤ (664532175848743540861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G031082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082F01AtanPositive.lo = N3.frac (2069174563862106429744789019671953977820340523717614948670301561490171677852251181464175304185387118568952791549149958310388145484477093099173752076384988664540463480653059903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5eac5ee48b16f49f
  have hBridge10 : q11EdgeS005G031082F01AtanPositive.hi = N3.frac (2069174563863596545139821812101238641315585550075448793053176514304358280364526924259806518253131166803250368443696138617193251931654993151513673132741395536347253407238219969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_843677fe0c7c5902
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1388657179316 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2069174563862106429744789019671953977820340523717614948670301561490171677852251181464175304185387118568952791549149958310388145484477093099173752076384988664540463480653059903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 267771163962254452821564042934535873360767688207738090613228405474662432384127870534717593862998290549708180200753885534718678515021215546668971302512004630328577462766665728 rfl
  have hInt13 : (2069174563862106429744789019671953977820340523717614948670301561490171677852251181464175304185387118568952791549149958310388145484477093099173752076384988664540463480653059903 : Int) * 1099511627776 < ((1388657179316 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1370560835289764553120037400327677502323661655836815836523158924257452532716411744184359087346116740104310605205089930005394558386194423676521956755970683369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G031082F01AtanPositive.lo) = N3.frac (1388657179316) 1099511627776 := root129_rdn_cert (1388657179316 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1388657179318 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2069174563863596545139821812101238641315585550075448793053176514304358280364526924259806518253131166803250368443696138617193251931654993151513673132741395536347253407238219969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 267838368276818315701472330601587064346253230921897710862344469425940450667569336836009722882270663190687200733387749720130489615507774665248394470865070979257458715938258943 rfl
  have hInt17 : (2069174563863596545139821812101238641315585550075448793053176514304358280364526924259806518253131166803250368443696138617193251931654993151513673132741395536347253407238219969 : Int) * 1099511627776 ≤ (1388657179318 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1370493630975200690240129112660626311338176113122656216274042860306174514432970277883066958326844367463331584672456065819982747285707864557942533587617617020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G031082F01AtanPositive.hi) = N3.frac (1388657179318) 1099511627776 := root129_rup_cert (1388657179318 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G031082F01AtanValue.lo = N3.frac (347164294829) (274877906944) := by simp only [q11EdgeS005G031082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G031082F01AtanValue.hi = N3.frac (694328589659) (549755813888) := by simp only [q11EdgeS005G031082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1388657179316 : Int) * 274877906944 = (347164294829 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G031082F01AtanPositive.lo) = q11EdgeS005G031082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1388657179318 : Int) * 549755813888 = (694328589659 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G031082F01AtanPositive.hi) = q11EdgeS005G031082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G031082F01 : EV := ⟨⟨((-276414379955 : Rat) / 1099511627776), ((-17275898747 : Rat) / 68719476736)⟩, ⟨((937255826449 : Rat) / 2199023255552), ((468627913225 : Rat) / 1099511627776)⟩, ⟨((347164294829 : Rat) / 274877906944), ((694328589659 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G031082F01AtU_exact : edge q11EdgeS005G031082F01U q11EdgeS005G031082Y = q11EdgeS005G031082F01 := by
  refine q11Edge082_exact q11EdgeS005G031082F01U q11EdgeS005G031082Y q11EdgeS005G031082F01LogArgument q11EdgeS005G031082F01AtanArgument q11EdgeS005G031082F01LogValue q11EdgeS005G031082F01AtanValue q11EdgeS005G031082F01
    q11EdgeS005G031082F01LogArgument_exact q11EdgeS005G031082F01AtanArgument_exact q11EdgeS005G031082F01LogValue_exact q11EdgeS005G031082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F01U = N3.frac (664532175848743540861) (455325664616049445000) := by simp only [q11EdgeS005G031082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 455325664616049445000 ≤ (664532175848743540861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G031082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082F01LogValue.lo = N3.frac (937255826449) (1099511627776) := by simp only [q11EdgeS005G031082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082F01LogValue.hi = N3.frac (468627913225) (549755813888) := by simp only [q11EdgeS005G031082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (937255826449 : Int) * (2199023255552 : Int) = (937255826449 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.lo) = N3.frac (937255826449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (468627913225 : Int) * (1099511627776 : Int) = (468627913225 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.hi) = N3.frac (468627913225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082F01AtanValue.lo = N3.frac (347164294829) (274877906944) := by simp only [q11EdgeS005G031082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082F01AtanValue.hi = N3.frac (694328589659) (549755813888) := by simp only [q11EdgeS005G031082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((937255826449 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261767429103 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.lo) - (1 : Rat)) = N3.frac (-1261767429103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (664532175848743540861 : Int) * (-1261767429103 : Int) * (1001271725340363142652902768640000 : Int) = (-838485055076891844544961001077683 : Int) * 455325664616049445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.lo) - (1 : Rat))) = N3.frac (-838485055076891844544961001077683) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3128974141688634820790321152 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (347164294829 : Int) * (3128974141688634820790321152 : Int) = (1833649789227114356371328125 : Int) * 91065132923209889 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082F01AtanValue.lo) = N3.frac (1833649789227114356371328125) (3128974141688634820790321152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3128974141688634820790321152 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-838485055076891844544961001077683 : Int) * 3128974141688634820790321152 + (1833649789227114356371328125 : Int) * 1001271725340363142652902768640000) * (1001271725340363142652902768640000 : Int) = (-251717122524215250506136001077683 : Int) * 1001271725340363142652902768640000 * 3128974141688634820790321152 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F01AtanValue.lo)) = N3.frac (-251717122524215250506136001077683) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((468627913225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-630883714551 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.hi) - (1 : Rat)) = N3.frac (-630883714551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (664532175848743540861 : Int) * (-630883714551 : Int) * (500635862670181571326451384320000 : Int) = (-419242527538113656184556128768411 : Int) * 455325664616049445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.hi) - (1 : Rat))) = N3.frac (-419242527538113656184556128768411) (500635862670181571326451384320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (694328589659 : Int) * (6257948283377269641580642304 : Int) = (3667299578459510505301796875 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082F01AtanValue.hi) = N3.frac (3667299578459510505301796875) (6257948283377269641580642304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-419242527538113656184556128768411 : Int) * 6257948283377269641580642304 + (3667299578459510505301796875 : Int) * 500635862670181571326451384320000) * (500635862670181571326451384320000 : Int) = (-125858561261352815760412378768411 : Int) * 500635862670181571326451384320000 * 6257948283377269641580642304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F01AtanValue.hi)) = N3.frac (-125858561261352815760412378768411) (500635862670181571326451384320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1001271725340363142652902768640000 : Nat) := by decide +kernel
  have hInt79 : (-276414379955 : Int) * 1001271725340363142652902768640000 ≤ (-251717122524215250506136001077683 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-251717122524215250506136001077683 : Int) * 1099511627776 < ((-276414379955 : Int)+1) * 1001271725340363142652902768640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F01AtanValue.lo))) = N3.frac (-276414379955) 1099511627776 := root129_rdn_cert (-276414379955 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (500635862670181571326451384320000 : Nat) := by decide +kernel
  have hInt83 : ((-276414379952 : Int)-1) * 500635862670181571326451384320000 < (-125858561261352815760412378768411 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-125858561261352815760412378768411 : Int) * 1099511627776 ≤ (-276414379952 : Int) * 500635862670181571326451384320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F01AtanValue.hi))) = N3.frac (-276414379952) 1099511627776 := root129_rup_cert (-276414379952 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082F01.g.lo = N3.frac (-276414379955) (1099511627776) := by simp only [q11EdgeS005G031082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-276414379955 : Int) * 1099511627776 = (-276414379955 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F01AtanValue.lo))) = q11EdgeS005G031082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082F01.g.hi = N3.frac (-17275898747) (68719476736) := by simp only [q11EdgeS005G031082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-276414379952 : Int) * 68719476736 = (-17275898747 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F01AtanValue.hi))) = q11EdgeS005G031082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082F01.l.lo = N3.frac (937255826449) (2199023255552) := by simp only [q11EdgeS005G031082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (937255826449 : Int) * 2199023255552 = (937255826449 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.lo) = q11EdgeS005G031082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082F01.l.hi = N3.frac (468627913225) (1099511627776) := by simp only [q11EdgeS005G031082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (468627913225 : Int) * 1099511627776 = (468627913225 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F01LogValue.hi) = q11EdgeS005G031082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082F01.a.lo = N3.frac (347164294829) (274877906944) := by simp only [q11EdgeS005G031082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (347164294829 : Int) * 274877906944 = (347164294829 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082F01AtanValue.lo = q11EdgeS005G031082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082F01.a.hi = N3.frac (694328589659) (549755813888) := by simp only [q11EdgeS005G031082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (694328589659 : Int) * 549755813888 = (694328589659 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082F01AtanValue.hi = q11EdgeS005G031082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082F01_exact : edge (q11EdgeS005G031082X + frequencyEdge 1) q11EdgeS005G031082Y = q11EdgeS005G031082F01 := by
  rw [q11EdgeS005G031082F01U_exact]
  exact q11EdgeS005G031082F01AtU_exact

end Li2Lean.P0.Q11Data
end
