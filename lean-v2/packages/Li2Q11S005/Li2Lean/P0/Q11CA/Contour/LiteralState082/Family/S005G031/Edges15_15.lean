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

def q11EdgeS005G031082E2U : Rat := ((-929107650307429516639 : Rat) / 455325664616049445000)
def q11EdgeS005G031082E2LogArgument : Rat := ((907876758080261967805888925025889177856321 : Rat) / 207321460858047141582429878684808025000000)
def q11EdgeS005G031082E2AtanArgument : Rat := ((-929107650307429516639 : Rat) / 211271702365625000000)
theorem q11EdgeS005G031082E2U_exact : q11EdgeS005G031082X - 2 = q11EdgeS005G031082E2U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 1 - (2 : Int) * 455325664616049445000) * (455325664616049445000 : Int) = (-929107650307429516639 : Int) * 455325664616049445000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X - (2 : Rat)) = N3.frac (-929107650307429516639) (455325664616049445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082E2U = N3.frac (-929107650307429516639) (455325664616049445000) := by simp only [q11EdgeS005G031082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-929107650307429516639 : Int) * 455325664616049445000 = (-929107650307429516639 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X - (2 : Rat)) = q11EdgeS005G031082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082E2LogArgument_exact : q11EdgeS005G031082E2U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082E2LogArgument := by
  have hBridge1 : q11EdgeS005G031082E2U = N3.frac (-929107650307429516639) (455325664616049445000) := by simp only [q11EdgeS005G031082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-929107650307429516639 : Int) * (-929107650307429516639 : Int) * (207321460858047141582429878684808025000000 : Int) = (863241025859792731584707284400889177856321 : Int) * 455325664616049445000 * 455325664616049445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E2U * q11EdgeS005G031082E2U) = N3.frac (863241025859792731584707284400889177856321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2U ^ 2) = (q11EdgeS005G031082E2U * q11EdgeS005G031082E2U) := pow_two q11EdgeS005G031082E2U
  have hBridge8 : (q11EdgeS005G031082E2U ^ 2) = N3.frac (863241025859792731584707284400889177856321) (207321460858047141582429878684808025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((863241025859792731584707284400889177856321 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 207321460858047141582429878684808025000000) * (207321460858047141582429878684808025000000 : Int) = (907876758080261967805888925025889177856321 : Int) * 207321460858047141582429878684808025000000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082E2U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (907876758080261967805888925025889177856321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082E2LogArgument = N3.frac (907876758080261967805888925025889177856321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (907876758080261967805888925025889177856321 : Int) * 207321460858047141582429878684808025000000 = (907876758080261967805888925025889177856321 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082E2U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082E2AtanArgument_exact : q11EdgeS005G031082E2U / q11EdgeS005G031082Y = q11EdgeS005G031082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G031082E2U = N3.frac (-929107650307429516639) (455325664616049445000) := by simp only [q11EdgeS005G031082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-929107650307429516639 : Int) * 91065132923209889 * (211271702365625000000 : Int) = (-929107650307429516639 : Int) * 455325664616049445000 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E2U / q11EdgeS005G031082Y) = N3.frac (-929107650307429516639) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082E2AtanArgument = N3.frac (-929107650307429516639) (211271702365625000000) := by simp only [q11EdgeS005G031082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-929107650307429516639 : Int) * 211271702365625000000 = (-929107650307429516639 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082E2U / q11EdgeS005G031082Y) = q11EdgeS005G031082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082E2LogK : Int := 2
def q11EdgeS005G031082E2LogDown : Rat := ((75231979721 : Rat) / 68719476736)
def q11EdgeS005G031082E2LogUp : Rat := ((1203711675537 : Rat) / 1099511627776)
def q11EdgeS005G031082E2LogY : Rat := ((6512502985 : Rat) / 143951456457)
theorem q11EdgeS005G031082E2LogK_exact : logRed q11EdgeS005G031082E2LogArgument = q11EdgeS005G031082E2LogK := by
  have hBridge1 : q11EdgeS005G031082E2LogArgument = N3.frac (907876758080261967805888925025889177856321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207321460858047141582429878684808025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (62609827497106009910202233360228548678081 : Int) * 907876758080261967805888925025889177856321 + (-274173290969412611718743105298973915872556 : Int) * 207321460858047141582429878684808025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082E2LogArgument.num = (907876758080261967805888925025889177856321 : Int) ∧ q11EdgeS005G031082E2LogArgument.den = (207321460858047141582429878684808025000000 : Nat) := N3.canonical hInt2 (62609827497106009910202233360228548678081) (-274173290969412611718743105298973915872556) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 907876758080261967805888925025889177856321 := by decide +kernel
  have hInt6 : (907876758080261967805888925025889177856321 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 907876758080261967805888925025889177856321 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 207321460858047141582429878684808025000000 := by decide +kernel
  have hInt9 : (207321460858047141582429878684808025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 207321460858047141582429878684808025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (829285843432188566329719514739232100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (907876758080261967805888925025889177856321 : Int) * 1 * (829285843432188566329719514739232100000000 : Int) = (907876758080261967805888925025889177856321 : Int) * 207321460858047141582429878684808025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082E2LogArgument / pow2z (2 : Int)) = N3.frac (907876758080261967805888925025889177856321) (829285843432188566329719514739232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (829285843432188566329719514739232100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (907876758080261967805888925025889177856321 : Int) * 3 ≤ (4 : Int) * 829285843432188566329719514739232100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G031082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (829285843432188566329719514739232100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 829285843432188566329719514739232100000000 ≤ (907876758080261967805888925025889177856321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G031082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 137 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 907876758080261967805888925025889177856321 : Int) - (Nat.log2 207321460858047141582429878684808025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G031082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G031082E2LogDown_exact : rdn (q11EdgeS005G031082E2LogArgument / pow2z q11EdgeS005G031082E2LogK) = q11EdgeS005G031082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G031082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G031082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E2LogArgument = N3.frac (907876758080261967805888925025889177856321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (829285843432188566329719514739232100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (907876758080261967805888925025889177856321 : Int) * 1 * (829285843432188566329719514739232100000000 : Int) = (907876758080261967805888925025889177856321 : Int) * 207321460858047141582429878684808025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E2LogArgument / pow2z q11EdgeS005G031082E2LogK) = N3.frac (907876758080261967805888925025889177856321) (829285843432188566329719514739232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (829285843432188566329719514739232100000000 : Nat) := by decide +kernel
  have hInt17 : (1203711675536 : Int) * 829285843432188566329719514739232100000000 ≤ (907876758080261967805888925025889177856321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (907876758080261967805888925025889177856321 : Int) * 1099511627776 < ((1203711675536 : Int)+1) * 829285843432188566329719514739232100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G031082E2LogArgument / pow2z q11EdgeS005G031082E2LogK)) = N3.frac (1203711675536) 1099511627776 := root129_rdn_cert (1203711675536 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082E2LogDown = N3.frac (75231979721) (68719476736) := by simp only [q11EdgeS005G031082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1203711675536 : Int) * 68719476736 = (75231979721 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G031082E2LogArgument / pow2z q11EdgeS005G031082E2LogK)) = q11EdgeS005G031082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082E2LogUp_exact : rup (q11EdgeS005G031082E2LogArgument / pow2z q11EdgeS005G031082E2LogK) = q11EdgeS005G031082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G031082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G031082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E2LogArgument = N3.frac (907876758080261967805888925025889177856321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (829285843432188566329719514739232100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (907876758080261967805888925025889177856321 : Int) * 1 * (829285843432188566329719514739232100000000 : Int) = (907876758080261967805888925025889177856321 : Int) * 207321460858047141582429878684808025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E2LogArgument / pow2z q11EdgeS005G031082E2LogK) = N3.frac (907876758080261967805888925025889177856321) (829285843432188566329719514739232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (829285843432188566329719514739232100000000 : Nat) := by decide +kernel
  have hInt17 : ((1203711675537 : Int)-1) * 829285843432188566329719514739232100000000 < (907876758080261967805888925025889177856321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (907876758080261967805888925025889177856321 : Int) * 1099511627776 ≤ (1203711675537 : Int) * 829285843432188566329719514739232100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G031082E2LogArgument / pow2z q11EdgeS005G031082E2LogK)) = N3.frac (1203711675537) 1099511627776 := root129_rup_cert (1203711675537 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082E2LogUp = N3.frac (1203711675537) (1099511627776) := by simp only [q11EdgeS005G031082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1203711675537 : Int) * 1099511627776 = (1203711675537 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G031082E2LogArgument / pow2z q11EdgeS005G031082E2LogK)) = q11EdgeS005G031082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082E2LogY_exact : logCoordinate q11EdgeS005G031082E2LogDown = q11EdgeS005G031082E2LogY := by
  have hBridge1 : q11EdgeS005G031082E2LogDown = N3.frac (75231979721) (68719476736) := by simp only [q11EdgeS005G031082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((75231979721 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (6512502985 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082E2LogDown - (1 : Rat)) = N3.frac (6512502985) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((75231979721 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (143951456457 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082E2LogDown + (1 : Rat)) = N3.frac (143951456457) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6512502985 : Int) * 68719476736 * (143951456457 : Int) = (6512502985 : Int) * 68719476736 * (143951456457 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082E2LogDown - (1 : Rat)) / (q11EdgeS005G031082E2LogDown + (1 : Rat))) = N3.frac (6512502985) (143951456457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082E2LogDown = ((q11EdgeS005G031082E2LogDown - (1 : Rat)) / (q11EdgeS005G031082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082E2LogDown = N3.frac (6512502985) (143951456457) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6512502985 : Int) * 143951456457 = (6512502985 : Int) * 143951456457 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082E2LogDown = q11EdgeS005G031082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082E2LogH0 : Rat := ((294406855000431739322413543165634388974408055712246348157294018783852368528441119399179936483191719717310908793948 : Rat) / 294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173)
def q11EdgeS005G031082E2LogH1 : Rat := ((4738400480223171244903034285561603122628946303986372906722576100456221346589885904816155919 : Rat) / 14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277)
def q11EdgeS005G031082E2LogH2 : Rat := ((686155539280034232526473255389911150601810006563414950350201785175648 : Rat) / 3425761381600550144618898027070532992342121769132621259487241368378865)
def q11EdgeS005G031082E2LogH3 : Rat := ((4730955940704744247989446463740665077970863511 : Rat) / 33063968487286263011322789682634550478919533677)
def q11EdgeS005G031082E2LogH4 : Rat := ((25369328248130438012596 : Rat) / 227942239977007236921339)
def q11EdgeS005G031082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082E2LogP1 : Rat := ((42412695129633910225 : Rat) / 20722021816091566992849)
def q11EdgeS005G031082E2LogP2 : Rat := ((1798836708159272008865563430223359550625 : Rat) / 429402188146574844302893372501747408817136801)
def q11EdgeS005G031082E2LogP3 : Rat := ((76293512891153451469006030367850984303613228058617592640625 : Rat) / 8898081510650779596412722148235150629460056543201613661005821736049)
def q11EdgeS005G031082E2LogP4 : Rat := ((3235813502621285936233921443584423713408553465008071427574356776355401937890625 : Rat) / 184386239185066461720327682748316176076717495944475591615988744335076952434036167548513601)
def q11EdgeS005G031082E2LogP5 : Rat := ((137239571583029458024929342072509116724889974374946054625894794119306629852340598994679307119140625 : Rat) / 3820855670980024974623472116867269615091589048591922549972566437520467308083486245436722181192841526763346239249)
def q11EdgeS005G031082E2LogP6 : Rat := ((5820700109272597881138532477006093194568119669730835617425722339661137404562270454804266291854422541982254160400390625 : Rat) / 79175854570185259888274124635064451418074567272155749678806335205461024340751409162566106351140061219468093241250463023388624226130401)
theorem q11EdgeS005G031082E2LogH6_exact : hsum (q11EdgeS005G031082E2LogY ^ 2) 6 0 = q11EdgeS005G031082E2LogH6 := by
  have hBridge1 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge8 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082E2LogH5_exact : hsum (q11EdgeS005G031082E2LogY ^ 2) 5 1 = q11EdgeS005G031082E2LogH5 := by
  have hBridge1 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge8 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42412695129633910225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20722021816091566992849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH6)) = q11EdgeS005G031082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082E2LogY ^ 2) 5 0 q11EdgeS005G031082E2LogH6 q11EdgeS005G031082E2LogH5 q11EdgeS005G031082E2LogH6_exact hBridge32
theorem q11EdgeS005G031082E2LogH4_exact : hsum (q11EdgeS005G031082E2LogY ^ 2) 4 2 = q11EdgeS005G031082E2LogH4 := by
  have hBridge1 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge8 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E2LogH4 = N3.frac (25369328248130438012596) (227942239977007236921339) := by simp only [q11EdgeS005G031082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (227942239977007236921339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42412695129633910225 : Int) * (1 : Int) * (227942239977007236921339 : Int) = (42412695129633910225 : Int) * 20722021816091566992849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH5) = N3.frac (42412695129633910225) (227942239977007236921339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (227942239977007236921339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (227942239977007236921339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 227942239977007236921339 + (42412695129633910225 : Int) * 9) * (227942239977007236921339 : Int) = (25369328248130438012596 : Int) * 9 * 227942239977007236921339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH5)) = N3.frac (25369328248130438012596) (227942239977007236921339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (227942239977007236921339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (227942239977007236921339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25369328248130438012596 : Int) * 227942239977007236921339 = (25369328248130438012596 : Int) * 227942239977007236921339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH5)) = q11EdgeS005G031082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082E2LogY ^ 2) 4 1 q11EdgeS005G031082E2LogH5 q11EdgeS005G031082E2LogH4 q11EdgeS005G031082E2LogH5_exact hBridge32
theorem q11EdgeS005G031082E2LogH3_exact : hsum (q11EdgeS005G031082E2LogY ^ 2) 3 3 = q11EdgeS005G031082E2LogH3 := by
  have hBridge1 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge8 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E2LogH3 = N3.frac (4730955940704744247989446463740665077970863511) (33063968487286263011322789682634550478919533677) := by simp only [q11EdgeS005G031082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082E2LogH4 = N3.frac (25369328248130438012596) (227942239977007236921339) := by simp only [q11EdgeS005G031082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (227942239977007236921339 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4723424069612323287331827097519221496988504811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42412695129633910225 : Int) * (25369328248130438012596 : Int) * (4723424069612323287331827097519221496988504811 : Int) = (1075981584631565808231338031634797283194100 : Int) * 20722021816091566992849 * 227942239977007236921339 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH4) = N3.frac (1075981584631565808231338031634797283194100) (4723424069612323287331827097519221496988504811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4723424069612323287331827097519221496988504811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33063968487286263011322789682634550478919533677 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4723424069612323287331827097519221496988504811 + (1075981584631565808231338031634797283194100 : Int) * 7) * (33063968487286263011322789682634550478919533677 : Int) = (4730955940704744247989446463740665077970863511 : Int) * 7 * 4723424069612323287331827097519221496988504811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH4)) = N3.frac (4730955940704744247989446463740665077970863511) (33063968487286263011322789682634550478919533677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33063968487286263011322789682634550478919533677 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33063968487286263011322789682634550478919533677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4730955940704744247989446463740665077970863511 : Int) * 33063968487286263011322789682634550478919533677 = (4730955940704744247989446463740665077970863511 : Int) * 33063968487286263011322789682634550478919533677 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH4)) = q11EdgeS005G031082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082E2LogY ^ 2) 3 2 q11EdgeS005G031082E2LogH4 q11EdgeS005G031082E2LogH3 q11EdgeS005G031082E2LogH4_exact hBridge32
theorem q11EdgeS005G031082E2LogH2_exact : hsum (q11EdgeS005G031082E2LogY ^ 2) 2 4 = q11EdgeS005G031082E2LogH2 := by
  have hBridge1 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge8 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E2LogH2 = N3.frac (686155539280034232526473255389911150601810006563414950350201785175648) (3425761381600550144618898027070532992342121769132621259487241368378865) := by simp only [q11EdgeS005G031082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082E2LogH3 = N3.frac (4730955940704744247989446463740665077970863511) (33063968487286263011322789682634550478919533677) := by simp only [q11EdgeS005G031082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33063968487286263011322789682634550478919533677 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (685152276320110028923779605414106598468424353826524251897448273675773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42412695129633910225 : Int) * (4730955940704744247989446463740665077970863511 : Int) * (685152276320110028923779605414106598468424353826524251897448273675773 : Int) = (200652591984840720538729995160910426677130547378139690550702299975 : Int) * 20722021816091566992849 * 33063968487286263011322789682634550478919533677 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH3) = N3.frac (200652591984840720538729995160910426677130547378139690550702299975) (685152276320110028923779605414106598468424353826524251897448273675773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (685152276320110028923779605414106598468424353826524251897448273675773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3425761381600550144618898027070532992342121769132621259487241368378865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 685152276320110028923779605414106598468424353826524251897448273675773 + (200652591984840720538729995160910426677130547378139690550702299975 : Int) * 5) * (3425761381600550144618898027070532992342121769132621259487241368378865 : Int) = (686155539280034232526473255389911150601810006563414950350201785175648 : Int) * 5 * 685152276320110028923779605414106598468424353826524251897448273675773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH3)) = N3.frac (686155539280034232526473255389911150601810006563414950350201785175648) (3425761381600550144618898027070532992342121769132621259487241368378865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3425761381600550144618898027070532992342121769132621259487241368378865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3425761381600550144618898027070532992342121769132621259487241368378865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (686155539280034232526473255389911150601810006563414950350201785175648 : Int) * 3425761381600550144618898027070532992342121769132621259487241368378865 = (686155539280034232526473255389911150601810006563414950350201785175648 : Int) * 3425761381600550144618898027070532992342121769132621259487241368378865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH3)) = q11EdgeS005G031082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082E2LogY ^ 2) 2 3 q11EdgeS005G031082E2LogH3 q11EdgeS005G031082E2LogH2 q11EdgeS005G031082E2LogH3_exact hBridge32
theorem q11EdgeS005G031082E2LogH1_exact : hsum (q11EdgeS005G031082E2LogY ^ 2) 1 5 = q11EdgeS005G031082E2LogH1 := by
  have hBridge1 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge8 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E2LogH1 = N3.frac (4738400480223171244903034285561603122628946303986372906722576100456221346589885904816155919) (14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277) := by simp only [q11EdgeS005G031082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082E2LogH2 = N3.frac (686155539280034232526473255389911150601810006563414950350201785175648) (3425761381600550144618898027070532992342121769132621259487241368378865) := by simp only [q11EdgeS005G031082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3425761381600550144618898027070532992342121769132621259487241368378865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42412695129633910225 : Int) * (686155539280034232526473255389911150601810006563414950350201785175648 : Int) * (14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 : Int) = (5820341139798727414623761688154603326530574744832721912198329189246234116290937737640160 : Int) * 20722021816091566992849 * 3425761381600550144618898027070532992342121769132621259487241368378865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH2) = N3.frac (5820341139798727414623761688154603326530574744832721912198329189246234116290937737640160) (14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 + (5820341139798727414623761688154603326530574744832721912198329189246234116290937737640160 : Int) * 3) * (14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 : Int) = (4738400480223171244903034285561603122628946303986372906722576100456221346589885904816155919 : Int) * 3 * 14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH2)) = N3.frac (4738400480223171244903034285561603122628946303986372906722576100456221346589885904816155919) (14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4738400480223171244903034285561603122628946303986372906722576100456221346589885904816155919 : Int) * 14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 = (4738400480223171244903034285561603122628946303986372906722576100456221346589885904816155919 : Int) * 14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH2)) = q11EdgeS005G031082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082E2LogY ^ 2) 1 4 q11EdgeS005G031082E2LogH2 q11EdgeS005G031082E2LogH1 q11EdgeS005G031082E2LogH2_exact hBridge32
theorem q11EdgeS005G031082E2LogH0_exact : hsum (q11EdgeS005G031082E2LogY ^ 2) 0 6 = q11EdgeS005G031082E2LogH0 := by
  have hBridge1 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge8 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082E2LogH0 = N3.frac (294406855000431739322413543165634388974408055712246348157294018783852368528441119399179936483191719717310908793948) (294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173) := by simp only [q11EdgeS005G031082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082E2LogH1 = N3.frac (4738400480223171244903034285561603122628946303986372906722576100456221346589885904816155919) (14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277) := by simp only [q11EdgeS005G031082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42412695129633910225 : Int) * (4738400480223171244903034285561603122628946303986372906722576100456221346589885904816155919 : Int) * (294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 : Int) = (200968334969816276406190166854628612355698970668311809406403094776385806012678500552328531342922156533248371775 : Int) * 20722021816091566992849 * 14197740417250117552465231571620345557907247187724620554431133313800925337420784901235547277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH1) = N3.frac (200968334969816276406190166854628612355698970668311809406403094776385806012678500552328531342922156533248371775) (294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 + (200968334969816276406190166854628612355698970668311809406403094776385806012678500552328531342922156533248371775 : Int) * 1) * (294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 : Int) = (294406855000431739322413543165634388974408055712246348157294018783852368528441119399179936483191719717310908793948 : Int) * 1 * 294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH1)) = N3.frac (294406855000431739322413543165634388974408055712246348157294018783852368528441119399179936483191719717310908793948) (294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (294406855000431739322413543165634388974408055712246348157294018783852368528441119399179936483191719717310908793948 : Int) * 294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 = (294406855000431739322413543165634388974408055712246348157294018783852368528441119399179936483191719717310908793948 : Int) * 294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082E2LogY ^ 2) * q11EdgeS005G031082E2LogH1)) = q11EdgeS005G031082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082E2LogY ^ 2) 0 5 q11EdgeS005G031082E2LogH1 q11EdgeS005G031082E2LogH0 q11EdgeS005G031082E2LogH1_exact hBridge32
theorem q11EdgeS005G031082E2LogP0_exact : (q11EdgeS005G031082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082E2LogP0 := by
  have hBridge1 : q11EdgeS005G031082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082E2LogP1_exact : (q11EdgeS005G031082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082E2LogP1 := by
  have hBridge1 : q11EdgeS005G031082E2LogP1 = N3.frac (42412695129633910225) (20722021816091566992849) := by simp only [q11EdgeS005G031082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge10 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (42412695129633910225 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 1 * 20722021816091566992849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E2LogP0 * (q11EdgeS005G031082E2LogY ^ 2)) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42412695129633910225 : Int) * 20722021816091566992849 = (42412695129633910225 : Int) * 20722021816091566992849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082E2LogP0 * (q11EdgeS005G031082E2LogY ^ 2)) = q11EdgeS005G031082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E2LogY ^ 2) 0 q11EdgeS005G031082E2LogP0 q11EdgeS005G031082E2LogP1 q11EdgeS005G031082E2LogP0_exact hBridge19
theorem q11EdgeS005G031082E2LogP2_exact : (q11EdgeS005G031082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082E2LogP2 := by
  have hBridge1 : q11EdgeS005G031082E2LogP2 = N3.frac (1798836708159272008865563430223359550625) (429402188146574844302893372501747408817136801) := by simp only [q11EdgeS005G031082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E2LogP1 = N3.frac (42412695129633910225) (20722021816091566992849) := by simp only [q11EdgeS005G031082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge10 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge9.trans hBridge8
  have hInt11 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (429402188146574844302893372501747408817136801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42412695129633910225 : Int) * (42412695129633910225 : Int) * (429402188146574844302893372501747408817136801 : Int) = (1798836708159272008865563430223359550625 : Int) * 20722021816091566992849 * 20722021816091566992849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E2LogP1 * (q11EdgeS005G031082E2LogY ^ 2)) = N3.frac (1798836708159272008865563430223359550625) (429402188146574844302893372501747408817136801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429402188146574844302893372501747408817136801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (429402188146574844302893372501747408817136801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1798836708159272008865563430223359550625 : Int) * 429402188146574844302893372501747408817136801 = (1798836708159272008865563430223359550625 : Int) * 429402188146574844302893372501747408817136801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082E2LogP1 * (q11EdgeS005G031082E2LogY ^ 2)) = q11EdgeS005G031082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E2LogY ^ 2) 1 q11EdgeS005G031082E2LogP1 q11EdgeS005G031082E2LogP2 q11EdgeS005G031082E2LogP1_exact hBridge19
theorem q11EdgeS005G031082E2LogP3_exact : (q11EdgeS005G031082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082E2LogP3 := by
  have hBridge1 : q11EdgeS005G031082E2LogP3 = N3.frac (76293512891153451469006030367850984303613228058617592640625) (8898081510650779596412722148235150629460056543201613661005821736049) := by simp only [q11EdgeS005G031082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E2LogP2 = N3.frac (1798836708159272008865563430223359550625) (429402188146574844302893372501747408817136801) := by simp only [q11EdgeS005G031082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge10 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge9.trans hBridge8
  have hInt11 : (429402188146574844302893372501747408817136801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8898081510650779596412722148235150629460056543201613661005821736049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1798836708159272008865563430223359550625 : Int) * (42412695129633910225 : Int) * (8898081510650779596412722148235150629460056543201613661005821736049 : Int) = (76293512891153451469006030367850984303613228058617592640625 : Int) * 429402188146574844302893372501747408817136801 * 20722021816091566992849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E2LogP2 * (q11EdgeS005G031082E2LogY ^ 2)) = N3.frac (76293512891153451469006030367850984303613228058617592640625) (8898081510650779596412722148235150629460056543201613661005821736049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8898081510650779596412722148235150629460056543201613661005821736049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8898081510650779596412722148235150629460056543201613661005821736049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76293512891153451469006030367850984303613228058617592640625 : Int) * 8898081510650779596412722148235150629460056543201613661005821736049 = (76293512891153451469006030367850984303613228058617592640625 : Int) * 8898081510650779596412722148235150629460056543201613661005821736049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082E2LogP2 * (q11EdgeS005G031082E2LogY ^ 2)) = q11EdgeS005G031082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E2LogY ^ 2) 2 q11EdgeS005G031082E2LogP2 q11EdgeS005G031082E2LogP3 q11EdgeS005G031082E2LogP2_exact hBridge19
theorem q11EdgeS005G031082E2LogP4_exact : (q11EdgeS005G031082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082E2LogP4 := by
  have hBridge1 : q11EdgeS005G031082E2LogP4 = N3.frac (3235813502621285936233921443584423713408553465008071427574356776355401937890625) (184386239185066461720327682748316176076717495944475591615988744335076952434036167548513601) := by simp only [q11EdgeS005G031082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E2LogP3 = N3.frac (76293512891153451469006030367850984303613228058617592640625) (8898081510650779596412722148235150629460056543201613661005821736049) := by simp only [q11EdgeS005G031082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge10 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge9.trans hBridge8
  have hInt11 : (8898081510650779596412722148235150629460056543201613661005821736049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (184386239185066461720327682748316176076717495944475591615988744335076952434036167548513601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (76293512891153451469006030367850984303613228058617592640625 : Int) * (42412695129633910225 : Int) * (184386239185066461720327682748316176076717495944475591615988744335076952434036167548513601 : Int) = (3235813502621285936233921443584423713408553465008071427574356776355401937890625 : Int) * 8898081510650779596412722148235150629460056543201613661005821736049 * 20722021816091566992849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E2LogP3 * (q11EdgeS005G031082E2LogY ^ 2)) = N3.frac (3235813502621285936233921443584423713408553465008071427574356776355401937890625) (184386239185066461720327682748316176076717495944475591615988744335076952434036167548513601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184386239185066461720327682748316176076717495944475591615988744335076952434036167548513601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (184386239185066461720327682748316176076717495944475591615988744335076952434036167548513601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3235813502621285936233921443584423713408553465008071427574356776355401937890625 : Int) * 184386239185066461720327682748316176076717495944475591615988744335076952434036167548513601 = (3235813502621285936233921443584423713408553465008071427574356776355401937890625 : Int) * 184386239185066461720327682748316176076717495944475591615988744335076952434036167548513601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082E2LogP3 * (q11EdgeS005G031082E2LogY ^ 2)) = q11EdgeS005G031082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E2LogY ^ 2) 3 q11EdgeS005G031082E2LogP3 q11EdgeS005G031082E2LogP4 q11EdgeS005G031082E2LogP3_exact hBridge19
theorem q11EdgeS005G031082E2LogP5_exact : (q11EdgeS005G031082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082E2LogP5 := by
  have hBridge1 : q11EdgeS005G031082E2LogP5 = N3.frac (137239571583029458024929342072509116724889974374946054625894794119306629852340598994679307119140625) (3820855670980024974623472116867269615091589048591922549972566437520467308083486245436722181192841526763346239249) := by simp only [q11EdgeS005G031082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E2LogP4 = N3.frac (3235813502621285936233921443584423713408553465008071427574356776355401937890625) (184386239185066461720327682748316176076717495944475591615988744335076952434036167548513601) := by simp only [q11EdgeS005G031082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge10 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge9.trans hBridge8
  have hInt11 : (184386239185066461720327682748316176076717495944475591615988744335076952434036167548513601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3820855670980024974623472116867269615091589048591922549972566437520467308083486245436722181192841526763346239249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3235813502621285936233921443584423713408553465008071427574356776355401937890625 : Int) * (42412695129633910225 : Int) * (3820855670980024974623472116867269615091589048591922549972566437520467308083486245436722181192841526763346239249 : Int) = (137239571583029458024929342072509116724889974374946054625894794119306629852340598994679307119140625 : Int) * 184386239185066461720327682748316176076717495944475591615988744335076952434036167548513601 * 20722021816091566992849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E2LogP4 * (q11EdgeS005G031082E2LogY ^ 2)) = N3.frac (137239571583029458024929342072509116724889974374946054625894794119306629852340598994679307119140625) (3820855670980024974623472116867269615091589048591922549972566437520467308083486245436722181192841526763346239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3820855670980024974623472116867269615091589048591922549972566437520467308083486245436722181192841526763346239249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3820855670980024974623472116867269615091589048591922549972566437520467308083486245436722181192841526763346239249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137239571583029458024929342072509116724889974374946054625894794119306629852340598994679307119140625 : Int) * 3820855670980024974623472116867269615091589048591922549972566437520467308083486245436722181192841526763346239249 = (137239571583029458024929342072509116724889974374946054625894794119306629852340598994679307119140625 : Int) * 3820855670980024974623472116867269615091589048591922549972566437520467308083486245436722181192841526763346239249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082E2LogP4 * (q11EdgeS005G031082E2LogY ^ 2)) = q11EdgeS005G031082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E2LogY ^ 2) 4 q11EdgeS005G031082E2LogP4 q11EdgeS005G031082E2LogP5 q11EdgeS005G031082E2LogP4_exact hBridge19
theorem q11EdgeS005G031082E2LogP6_exact : (q11EdgeS005G031082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082E2LogP6 := by
  have hBridge1 : q11EdgeS005G031082E2LogP6 = N3.frac (5820700109272597881138532477006093194568119669730835617425722339661137404562270454804266291854422541982254160400390625) (79175854570185259888274124635064451418074567272155749678806335205461024340751409162566106351140061219468093241250463023388624226130401) := by simp only [q11EdgeS005G031082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082E2LogP5 = N3.frac (137239571583029458024929342072509116724889974374946054625894794119306629852340598994679307119140625) (3820855670980024974623472116867269615091589048591922549972566437520467308083486245436722181192841526763346239249) := by simp only [q11EdgeS005G031082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge10 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge9.trans hBridge8
  have hInt11 : (3820855670980024974623472116867269615091589048591922549972566437520467308083486245436722181192841526763346239249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (79175854570185259888274124635064451418074567272155749678806335205461024340751409162566106351140061219468093241250463023388624226130401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137239571583029458024929342072509116724889974374946054625894794119306629852340598994679307119140625 : Int) * (42412695129633910225 : Int) * (79175854570185259888274124635064451418074567272155749678806335205461024340751409162566106351140061219468093241250463023388624226130401 : Int) = (5820700109272597881138532477006093194568119669730835617425722339661137404562270454804266291854422541982254160400390625 : Int) * 3820855670980024974623472116867269615091589048591922549972566437520467308083486245436722181192841526763346239249 * 20722021816091566992849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082E2LogP5 * (q11EdgeS005G031082E2LogY ^ 2)) = N3.frac (5820700109272597881138532477006093194568119669730835617425722339661137404562270454804266291854422541982254160400390625) (79175854570185259888274124635064451418074567272155749678806335205461024340751409162566106351140061219468093241250463023388624226130401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79175854570185259888274124635064451418074567272155749678806335205461024340751409162566106351140061219468093241250463023388624226130401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (79175854570185259888274124635064451418074567272155749678806335205461024340751409162566106351140061219468093241250463023388624226130401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5820700109272597881138532477006093194568119669730835617425722339661137404562270454804266291854422541982254160400390625 : Int) * 79175854570185259888274124635064451418074567272155749678806335205461024340751409162566106351140061219468093241250463023388624226130401 = (5820700109272597881138532477006093194568119669730835617425722339661137404562270454804266291854422541982254160400390625 : Int) * 79175854570185259888274124635064451418074567272155749678806335205461024340751409162566106351140061219468093241250463023388624226130401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082E2LogP5 * (q11EdgeS005G031082E2LogY ^ 2)) = q11EdgeS005G031082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E2LogY ^ 2) 5 q11EdgeS005G031082E2LogP5 q11EdgeS005G031082E2LogP6 q11EdgeS005G031082E2LogP5_exact hBridge19
def q11EdgeS005G031082E2LogPositive : QI := ⟨((405950166019 : Rat) / 274877906944), ((811900332039 : Rat) / 549755813888)⟩
theorem q11EdgeS005G031082E2LogPositive_exact : logPos q11EdgeS005G031082E2LogArgument q11EdgeS005G031082E2LogK = q11EdgeS005G031082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082E2LogArgument q11EdgeS005G031082E2LogK q11EdgeS005G031082E2LogDown q11EdgeS005G031082E2LogUp q11EdgeS005G031082E2LogY q11EdgeS005G031082E2LogH0 q11EdgeS005G031082E2LogP6 q11EdgeS005G031082E2LogPositive
    q11EdgeS005G031082E2LogDown_exact q11EdgeS005G031082E2LogUp_exact q11EdgeS005G031082E2LogY_exact q11EdgeS005G031082E2LogH0_exact q11EdgeS005G031082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E2LogDown = N3.frac (75231979721) (68719476736) := by simp only [q11EdgeS005G031082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082E2LogUp = N3.frac (1203711675537) (1099511627776) := by simp only [q11EdgeS005G031082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082E2LogY = N3.frac (6512502985) (143951456457) := by simp only [q11EdgeS005G031082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082E2LogH0 = N3.frac (294406855000431739322413543165634388974408055712246348157294018783852368528441119399179936483191719717310908793948) (294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173) := by simp only [q11EdgeS005G031082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082E2LogP6 = N3.frac (5820700109272597881138532477006093194568119669730835617425722339661137404562270454804266291854422541982254160400390625) (79175854570185259888274124635064451418074567272155749678806335205461024340751409162566106351140061219468093241250463023388624226130401) := by simp only [q11EdgeS005G031082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (75231979721 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (143951456457 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 143951456457 ≤ (6512502985 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G031082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6512502985 : Int) * (294406855000431739322413543165634388974408055712246348157294018783852368528441119399179936483191719717310908793948 : Int) * (42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061 : Int) = (1917325521994773878625960077270620307614483551434050643429726546852484619840792847483900742898896476986270649693649099934780 : Int) * 143951456457 * 294205886665461923046007352998779760362052356741578036347887615689075982722428440898627607951848797560777660422173 := by decide +kernel
  have hBridge21 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogH0) = N3.frac (1917325521994773878625960077270620307614483551434050643429726546852484619840792847483900742898896476986270649693649099934780) (42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1917325521994773878625960077270620307614483551434050643429726546852484619840792847483900742898896476986270649693649099934780 : Int) * (42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061 : Int) = (3834651043989547757251920154541240615228967102868101286859453093704969239681585694967801485797792953972541299387298199869560 : Int) * 1 * 42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogH0)) = N3.frac (3834651043989547757251920154541240615228967102868101286859453093704969239681585694967801485797792953972541299387298199869560) (42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (79175854570185259888274124635064451418074567272155749678806335205461024340751409162566106351140061219468093241250463023388624226130401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11397479581605787889230121337284271393697552973456845668410881898064668793998293606726525692790169674942575544918682024142416112876945741155449257 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6512502985 : Int) * (5820700109272597881138532477006093194568119669730835617425722339661137404562270454804266291854422541982254160400390625 : Int) * (11397479581605787889230121337284271393697552973456845668410881898064668793998293606726525692790169674942575544918682024142416112876945741155449257 : Int) = (37907326836427619879619367955021625792813065134959281105029334752824341235706938955290091816436807990110718036636212740478515625 : Int) * 143951456457 * 79175854570185259888274124635064451418074567272155749678806335205461024340751409162566106351140061219468093241250463023388624226130401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogP6) = N3.frac (37907326836427619879619367955021625792813065134959281105029334752824341235706938955290091816436807990110718036636212740478515625) (11397479581605787889230121337284271393697552973456845668410881898064668793998293606726525692790169674942575544918682024142416112876945741155449257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (143951456457 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (6512502985 : Int) * (6512502985 : Int) * (20722021816091566992849 : Int) = (42412695129633910225 : Int) * 143951456457 * 143951456457 := by decide +kernel
  have hBridge36 : (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) = N3.frac (42412695129633910225) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G031082E2LogY ^ 2) = (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogY) := pow_two q11EdgeS005G031082E2LogY
  have hBridge38 : (q11EdgeS005G031082E2LogY ^ 2) = N3.frac (42412695129633910225) (20722021816091566992849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 20722021816091566992849 - (42412695129633910225 : Int) * 1) * (20722021816091566992849 : Int) = (20679609120961933082624 : Int) * 1 * 20722021816091566992849 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G031082E2LogY ^ 2)) = N3.frac (20679609120961933082624) (20722021816091566992849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (11397479581605787889230121337284271393697552973456845668410881898064668793998293606726525692790169674942575544918682024142416112876945741155449257 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (20722021816091566992849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11374151846936312059819089173596589780520962228383113967489131337000688118480161381409046426027193839050688738849794622580973004844008426891640832 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (20679609120961933082624 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (37907326836427619879619367955021625792813065134959281105029334752824341235706938955290091816436807990110718036636212740478515625 : Int) * 20722021816091566992849 * (11374151846936312059819089173596589780520962228383113967489131337000688118480161381409046426027193839050688738849794622580973004844008426891640832 : Int) = (37907326836427619879619367955021625792813065134959281105029334752824341235706938955290091816436807990110718036636212740478515625 : Int) * 11397479581605787889230121337284271393697552973456845668410881898064668793998293606726525692790169674942575544918682024142416112876945741155449257 * (20679609120961933082624 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogP6) / ((1 : Rat) - (q11EdgeS005G031082E2LogY ^ 2))) = N3.frac (37907326836427619879619367955021625792813065134959281105029334752824341235706938955290091816436807990110718036636212740478515625) (11374151846936312059819089173596589780520962228383113967489131337000688118480161381409046426027193839050688738849794622580973004844008426891640832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (11374151846936312059819089173596589780520962228383113967489131337000688118480161381409046426027193839050688738849794622580973004844008426891640832 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5687075923468156029909544586798294890260481114191556983744565668500344059240080690704523213013596919525344369424897311290486502422004213445820416 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (37907326836427619879619367955021625792813065134959281105029334752824341235706938955290091816436807990110718036636212740478515625 : Int) * (5687075923468156029909544586798294890260481114191556983744565668500344059240080690704523213013596919525344369424897311290486502422004213445820416 : Int) = (37907326836427619879619367955021625792813065134959281105029334752824341235706938955290091816436807990110718036636212740478515625 : Int) * 1 * 11374151846936312059819089173596589780520962228383113967489131337000688118480161381409046426027193839050688738849794622580973004844008426891640832 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogP6) / ((1 : Rat) - (q11EdgeS005G031082E2LogY ^ 2)))) = N3.frac (37907326836427619879619367955021625792813065134959281105029334752824341235706938955290091816436807990110718036636212740478515625) (5687075923468156029909544586798294890260481114191556983744565668500344059240080690704523213013596919525344369424897311290486502422004213445820416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G031082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G031082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G031082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G031082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1203711675537 : Int) * 68719476736 - (75231979721 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge70 : (q11EdgeS005G031082E2LogUp - q11EdgeS005G031082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1203711675536 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (75231979721 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 68719476736 * (1203711675536 : Int) = (1 : Int) * 1099511627776 * (75231979721 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G031082E2LogUp - q11EdgeS005G031082E2LogDown) / q11EdgeS005G031082E2LogDown) = N3.frac (1) (1203711675536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (5687075923468156029909544586798294890260481114191556983744565668500344059240080690704523213013596919525344369424897311290486502422004213445820416 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (145968282035682671434344977727822902183352348597583295916110518824842164187162071061416095800682320934483838815239030989789153562164774811776057344 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((3834651043989547757251920154541240615228967102868101286859453093704969239681585694967801485797792953972541299387298199869560 : Int) * 5687075923468156029909544586798294890260481114191556983744565668500344059240080690704523213013596919525344369424897311290486502422004213445820416 - (37907326836427619879619367955021625792813065134959281105029334752824341235706938955290091816436807990110718036636212740478515625 : Int) * 42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061) * (145968282035682671434344977727822902183352348597583295916110518824842164187162071061416095800682320934483838815239030989789153562164774811776057344 : Int) = (13216514117498740807891037809479732097770277328810884006741975125601796886997264681447190107492298196637620647544717564650388730713614981968519865 : Int) * 42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061 * 5687075923468156029909544586798294890260481114191556983744565668500344059240080690704523213013596919525344369424897311290486502422004213445820416 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogP6) / ((1 : Rat) - (q11EdgeS005G031082E2LogY ^ 2))))) = N3.frac (13216514117498740807891037809479732097770277328810884006741975125601796886997264681447190107492298196637620647544717564650388730713614981968519865) (145968282035682671434344977727822902183352348597583295916110518824842164187162071061416095800682320934483838815239030989789153562164774811776057344) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G031082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (145968282035682671434344977727822902183352348597583295916110518824842164187162071061416095800682320934483838815239030989789153562164774811776057344 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (69603100793687186925098885406409693805385755823890350301795253193303186505871806650836990261403236834756774337405696387190415173609149366272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((13216514117498740807891037809479732097770277328810884006741975125601796886997264681447190107492298196637620647544717564650388730713614981968519865 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 145968282035682671434344977727822902183352348597583295916110518824842164187162071061416095800682320934483838815239030989789153562164774811776057344) * (69603100793687186925098885406409693805385755823890350301795253193303186505871806650836990261403236834756774337405696387190415173609149366272000000000000000000000 : Int) = (102792511179887512524668265776703418723313742269547857365165648369554839547607100440857077449998969367226051816474040841498497823668494421061274956064188275144973 : Int) * 145968282035682671434344977727822902183352348597583295916110518824842164187162071061416095800682320934483838815239030989789153562164774811776057344 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogP6) / ((1 : Rat) - (q11EdgeS005G031082E2LogY ^ 2))))) + ((q11EdgeS005G031082E2LogK : Rat) * L2.lo)) = N3.frac (102792511179887512524668265776703418723313742269547857365165648369554839547607100440857077449998969367226051816474040841498497823668494421061274956064188275144973) (69603100793687186925098885406409693805385755823890350301795253193303186505871806650836990261403236834756774337405696387190415173609149366272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (5687075923468156029909544586798294890260481114191556983744565668500344059240080690704523213013596919525344369424897311290486502422004213445820416 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (437904846107048014303034933183468706550057045792749887748331556474526492561486213184248287402046962803451516445717092969367460686494324435328172032 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((3834651043989547757251920154541240615228967102868101286859453093704969239681585694967801485797792953972541299387298199869560 : Int) * 5687075923468156029909544586798294890260481114191556983744565668500344059240080690704523213013596919525344369424897311290486502422004213445820416 + (37907326836427619879619367955021625792813065134959281105029334752824341235706938955290091816436807990110718036636212740478515625 : Int) * 42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061) * (437904846107048014303034933183468706550057045792749887748331556474526492561486213184248287402046962803451516445717092969367460686494324435328172032 : Int) = (39649542352496228261401446238292657754693497059763024113437956160534680835509345979290120621345493704587001673902583171001743834117606979596965845 : Int) * 42351365883716318941148812282905673047890874386639501100800507413795571377432142027317190057138629134718093195320768846821061 * 5687075923468156029909544586798294890260481114191556983744565668500344059240080690704523213013596919525344369424897311290486502422004213445820416 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogP6) / ((1 : Rat) - (q11EdgeS005G031082E2LogY ^ 2))))) = N3.frac (39649542352496228261401446238292657754693497059763024113437956160534680835509345979290120621345493704587001673902583171001743834117606979596965845) (437904846107048014303034933183468706550057045792749887748331556474526492561486213184248287402046962803451516445717092969367460686494324435328172032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (437904846107048014303034933183468706550057045792749887748331556474526492561486213184248287402046962803451516445717092969367460686494324435328172032 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1203711675536 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (437904846107048014303034933183468706550057045792749887748331556474526492561486213184248287402046962803451516445717092969367460686494324435328172032 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((39649542352496228261401446238292657754693497059763024113437956160534680835509345979290120621345493704587001673902583171001743834117606979596965845 : Int) * 1203711675536 + (1 : Int) * 437904846107048014303034933183468706550057045792749887748331556474526492561486213184248287402046962803451516445717092969367460686494324435328172032) * (437904846107048014303034933183468706550057045792749887748331556474526492561486213184248287402046962803451516445717092969367460686494324435328172032 : Int) = (39649542352860023724224429695880136749542142990950144007972877593674069193034261015881530066278602644415055240846357147908509518970951160715007957 : Int) * 437904846107048014303034933183468706550057045792749887748331556474526492561486213184248287402046962803451516445717092969367460686494324435328172032 * 1203711675536 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogP6) / ((1 : Rat) - (q11EdgeS005G031082E2LogY ^ 2))))) + ((q11EdgeS005G031082E2LogUp - q11EdgeS005G031082E2LogDown) / q11EdgeS005G031082E2LogDown)) = N3.frac (39649542352860023724224429695880136749542142990950144007972877593674069193034261015881530066278602644415055240846357147908509518970951160715007957) (437904846107048014303034933183468706550057045792749887748331556474526492561486213184248287402046962803451516445717092969367460686494324435328172032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G031082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (437904846107048014303034933183468706550057045792749887748331556474526492561486213184248287402046962803451516445717092969367460686494324435328172032 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (208809302381061560775296656219229081416157267471671050905385759579909559517615419952510970784209710504270323012217089161571245520827448098816000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((39649542352860023724224429695880136749542142990950144007972877593674069193034261015881530066278602644415055240846357147908509518970951160715007957 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 437904846107048014303034933183468706550057045792749887748331556474526492561486213184248287402046962803451516445717092969367460686494324435328172032) * (208809302381061560775296656219229081416157267471671050905385759579909559517615419952510970784209710504270323012217089161571245520827448098816000000000000000000000 : Int) = (308377533539836011552727906556172571388312322881262261346846902721872420744118265054570158860295007848797434296647454011943349591935935801077207552601224116163801 : Int) * 437904846107048014303034933183468706550057045792749887748331556474526492561486213184248287402046962803451516445717092969367460686494324435328172032 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogP6) / ((1 : Rat) - (q11EdgeS005G031082E2LogY ^ 2))))) + ((q11EdgeS005G031082E2LogUp - q11EdgeS005G031082E2LogDown) / q11EdgeS005G031082E2LogDown)) + ((q11EdgeS005G031082E2LogK : Rat) * L2.hi)) = N3.frac (308377533539836011552727906556172571388312322881262261346846902721872420744118265054570158860295007848797434296647454011943349591935935801077207552601224116163801) (208809302381061560775296656219229081416157267471671050905385759579909559517615419952510970784209710504270323012217089161571245520827448098816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (69603100793687186925098885406409693805385755823890350301795253193303186505871806650836990261403236834756774337405696387190415173609149366272000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1623800664076 : Int) * 69603100793687186925098885406409693805385755823890350301795253193303186505871806650836990261403236834756774337405696387190415173609149366272000000000000000000000 ≤ (102792511179887512524668265776703418723313742269547857365165648369554839547607100440857077449998969367226051816474040841498497823668494421061274956064188275144973 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (102792511179887512524668265776703418723313742269547857365165648369554839547607100440857077449998969367226051816474040841498497823668494421061274956064188275144973 : Int) * 1099511627776 < ((1623800664076 : Int)+1) * 69603100793687186925098885406409693805385755823890350301795253193303186505871806650836990261403236834756774337405696387190415173609149366272000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogP6) / ((1 : Rat) - (q11EdgeS005G031082E2LogY ^ 2))))) + ((q11EdgeS005G031082E2LogK : Rat) * L2.lo))) = N3.frac (1623800664076) 1099511627776 := root129_rdn_cert (1623800664076 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (208809302381061560775296656219229081416157267471671050905385759579909559517615419952510970784209710504270323012217089161571245520827448098816000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1623800664078 : Int)-1) * 208809302381061560775296656219229081416157267471671050905385759579909559517615419952510970784209710504270323012217089161571245520827448098816000000000000000000000 < (308377533539836011552727906556172571388312322881262261346846902721872420744118265054570158860295007848797434296647454011943349591935935801077207552601224116163801 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (308377533539836011552727906556172571388312322881262261346846902721872420744118265054570158860295007848797434296647454011943349591935935801077207552601224116163801 : Int) * 1099511627776 ≤ (1623800664078 : Int) * 208809302381061560775296656219229081416157267471671050905385759579909559517615419952510970784209710504270323012217089161571245520827448098816000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogP6) / ((1 : Rat) - (q11EdgeS005G031082E2LogY ^ 2))))) + ((q11EdgeS005G031082E2LogUp - q11EdgeS005G031082E2LogDown) / q11EdgeS005G031082E2LogDown)) + ((q11EdgeS005G031082E2LogK : Rat) * L2.hi))) = N3.frac (1623800664078) 1099511627776 := root129_rup_cert (1623800664078 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G031082E2LogPositive.lo = N3.frac (405950166019) (274877906944) := by simp only [q11EdgeS005G031082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G031082E2LogPositive.hi = N3.frac (811900332039) (549755813888) := by simp only [q11EdgeS005G031082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1623800664076 : Int) * 274877906944 = (405950166019 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogP6) / ((1 : Rat) - (q11EdgeS005G031082E2LogY ^ 2))))) + ((q11EdgeS005G031082E2LogK : Rat) * L2.lo))) = q11EdgeS005G031082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1623800664078 : Int) * 549755813888 = (811900332039 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082E2LogY * q11EdgeS005G031082E2LogP6) / ((1 : Rat) - (q11EdgeS005G031082E2LogY ^ 2))))) + ((q11EdgeS005G031082E2LogUp - q11EdgeS005G031082E2LogDown) / q11EdgeS005G031082E2LogDown)) + ((q11EdgeS005G031082E2LogK : Rat) * L2.hi))) = q11EdgeS005G031082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G031082E2LogValue : QI := ⟨((405950166019 : Rat) / 274877906944), ((811900332039 : Rat) / 549755813888)⟩
theorem q11EdgeS005G031082E2LogValue_exact : logI q11EdgeS005G031082E2LogArgument = q11EdgeS005G031082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082E2LogArgument q11EdgeS005G031082E2LogK q11EdgeS005G031082E2LogPositive q11EdgeS005G031082E2LogValue q11EdgeS005G031082E2LogK_exact q11EdgeS005G031082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E2LogArgument = N3.frac (907876758080261967805888925025889177856321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 207321460858047141582429878684808025000000 < (907876758080261967805888925025889177856321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082E2LogPositive.lo = N3.frac (405950166019) (274877906944) := by simp only [q11EdgeS005G031082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082E2LogPositive.hi = N3.frac (811900332039) (549755813888) := by simp only [q11EdgeS005G031082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082E2LogValue.lo = N3.frac (405950166019) (274877906944) := by simp only [q11EdgeS005G031082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082E2LogValue.hi = N3.frac (811900332039) (549755813888) := by simp only [q11EdgeS005G031082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (405950166019 : Int) * 274877906944 = (405950166019 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082E2LogPositive.lo = q11EdgeS005G031082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (811900332039 : Int) * 549755813888 = (811900332039 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082E2LogPositive.hi = q11EdgeS005G031082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082E2AtanMagnitude : Rat := ((929107650307429516639 : Rat) / 211271702365625000000)
def q11EdgeS005G031082E2AtanReduced : Rat := ((211271702365625000000 : Rat) / 929107650307429516639)
def q11EdgeS005G031082E2AtanRatio : Rat := ((-84020840844929516639 : Rat) / 3927702303595343066556)
def q11EdgeS005G031082E2AtanDown : Rat := ((-1470037129 : Rat) / 68719476736)
def q11EdgeS005G031082E2AtanUp : Rat := ((-23520594063 : Rat) / 1099511627776)
def q11EdgeS005G031082E2AtanIndex : Nat := 1
theorem q11EdgeS005G031082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082E2AtanArgument = q11EdgeS005G031082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082E2AtanArgument = N3.frac (-929107650307429516639) (211271702365625000000) := by simp only [q11EdgeS005G031082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-929107650307429516639 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G031082E2AtanArgument) = N3.frac (929107650307429516639) (211271702365625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-929107650307429516639) (211271702365625000000))
  have hBridge8 : q11EdgeS005G031082E2AtanMagnitude = N3.frac (929107650307429516639) (211271702365625000000) := by simp only [q11EdgeS005G031082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (929107650307429516639 : Int) * 211271702365625000000 = (929107650307429516639 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G031082E2AtanArgument) = q11EdgeS005G031082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G031082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082E2AtanMagnitude = q11EdgeS005G031082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G031082E2AtanMagnitude = N3.frac (929107650307429516639) (211271702365625000000) := by simp only [q11EdgeS005G031082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 211271702365625000000 < (929107650307429516639 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G031082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (929107650307429516639 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (929107650307429516639 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 211271702365625000000 * (929107650307429516639 : Int) = (211271702365625000000 : Int) * 1 * (929107650307429516639 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G031082E2AtanMagnitude) = N3.frac (211271702365625000000) (929107650307429516639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G031082E2AtanReduced = N3.frac (211271702365625000000) (929107650307429516639) := by simp only [q11EdgeS005G031082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (929107650307429516639 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (929107650307429516639 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (211271702365625000000 : Int) * 929107650307429516639 = (211271702365625000000 : Int) * 929107650307429516639 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G031082E2AtanMagnitude) = q11EdgeS005G031082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G031082E2AtanIndex_exact : atIdx q11EdgeS005G031082E2AtanReduced = q11EdgeS005G031082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G031082E2AtanReduced = N3.frac (211271702365625000000) (929107650307429516639) := by simp only [q11EdgeS005G031082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (929107650307429516639 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 929107650307429516639 ≤ (211271702365625000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (929107650307429516639 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (211271702365625000000 : Int) * 8 < (3 : Int) * 929107650307429516639 := by decide +kernel
  have hBridge25 : q11EdgeS005G031082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G031082E2AtanIndex]
theorem q11EdgeS005G031082E2AtanRatio_exact : (q11EdgeS005G031082E2AtanReduced - (q11EdgeS005G031082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082E2AtanReduced * ((q11EdgeS005G031082E2AtanIndex : Rat) / 4)) = q11EdgeS005G031082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G031082E2AtanReduced = N3.frac (211271702365625000000) (929107650307429516639) := by simp only [q11EdgeS005G031082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G031082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G031082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G031082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (929107650307429516639 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3716430601229718066556 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((211271702365625000000 : Int) * 4 - (1 : Int) * 929107650307429516639) * (3716430601229718066556 : Int) = (-84020840844929516639 : Int) * 929107650307429516639 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082E2AtanReduced - ((q11EdgeS005G031082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-84020840844929516639) (3716430601229718066556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (929107650307429516639 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (929107650307429516639 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (211271702365625000000 : Int) * (1 : Int) * (929107650307429516639 : Int) = (52817925591406250000 : Int) * 929107650307429516639 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082E2AtanReduced * ((q11EdgeS005G031082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (52817925591406250000) (929107650307429516639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (929107650307429516639 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (929107650307429516639 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 929107650307429516639 + (52817925591406250000 : Int) * 1) * (929107650307429516639 : Int) = (981925575898835766639 : Int) * 1 * 929107650307429516639 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082E2AtanReduced * ((q11EdgeS005G031082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (981925575898835766639) (929107650307429516639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3716430601229718066556 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (929107650307429516639 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3927702303595343066556 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (981925575898835766639 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-84020840844929516639 : Int) * 929107650307429516639 * (3927702303595343066556 : Int) = (-84020840844929516639 : Int) * 3716430601229718066556 * (981925575898835766639 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082E2AtanReduced - ((q11EdgeS005G031082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082E2AtanReduced * ((q11EdgeS005G031082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-84020840844929516639) (3927702303595343066556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082E2AtanRatio = N3.frac (-84020840844929516639) (3927702303595343066556) := by simp only [q11EdgeS005G031082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3927702303595343066556 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3927702303595343066556 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-84020840844929516639 : Int) * 3927702303595343066556 = (-84020840844929516639 : Int) * 3927702303595343066556 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082E2AtanReduced - ((q11EdgeS005G031082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082E2AtanReduced * ((q11EdgeS005G031082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082E2AtanDown_exact : rdn q11EdgeS005G031082E2AtanRatio = q11EdgeS005G031082E2AtanDown := by
  have hBridge1 : q11EdgeS005G031082E2AtanRatio = N3.frac (-84020840844929516639) (3927702303595343066556) := by simp only [q11EdgeS005G031082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3927702303595343066556 : Nat) := by decide +kernel
  have hInt3 : (-23520594064 : Int) * 3927702303595343066556 ≤ (-84020840844929516639 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-84020840844929516639 : Int) * 1099511627776 < ((-23520594064 : Int)+1) * 3927702303595343066556 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082E2AtanRatio) = N3.frac (-23520594064) 1099511627776 := root129_rdn_cert (-23520594064 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-23520594064 : Int) * 68719476736 = (-1470037129 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082E2AtanRatio) = q11EdgeS005G031082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082E2AtanUp_exact : rup q11EdgeS005G031082E2AtanRatio = q11EdgeS005G031082E2AtanUp := by
  have hBridge1 : q11EdgeS005G031082E2AtanRatio = N3.frac (-84020840844929516639) (3927702303595343066556) := by simp only [q11EdgeS005G031082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3927702303595343066556 : Nat) := by decide +kernel
  have hInt3 : ((-23520594063 : Int)-1) * 3927702303595343066556 < (-84020840844929516639 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-84020840844929516639 : Int) * 1099511627776 ≤ (-23520594063 : Int) * 3927702303595343066556 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082E2AtanRatio) = N3.frac (-23520594063) 1099511627776 := root129_rup_cert (-23520594063 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082E2AtanUp = N3.frac (-23520594063) (1099511627776) := by simp only [q11EdgeS005G031082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-23520594063 : Int) * 1099511627776 = (-23520594063 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082E2AtanRatio) = q11EdgeS005G031082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082E2AtanH0 : Rat := ((739678098939985061067074669241962268514547641985927051548186275183008643923257772183998868401243022533780434143 : Rat) / (315 * 2 ^ 360))
def q11EdgeS005G031082E2AtanH1 : Rat := ((52204606915719786420178735126911650850050421004800198436175884255146075018678362085982417 : Rat) / (315 * 2 ^ 288))
def q11EdgeS005G031082E2AtanH2 : Rat := ((6632506501534558635712284620462954036755828628204186821616177698943 : Rat) / (315 * 2 ^ 216))
def q11EdgeS005G031082E2AtanH3 : Rat := ((200635297992307929664876835785644642854485565 : Rat) / (63 * 2 ^ 144))
def q11EdgeS005G031082E2AtanH4 : Rat := ((4720598384465486389717 : Rat) / (9 * 2 ^ 72))
def q11EdgeS005G031082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082E2AtanP1 : Rat := ((2161009160638562641 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G031082E2AtanP2 : Rat := ((4669960592363785033277345366480894881 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G031082E2AtanP3 : Rat := ((10091827619919227878408991161054625345527263071254740721 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G031082E2AtanP4 : Rat := ((21808531934230714002861562486115752906001278432616654035788202778572004161 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G031082E2AtanP5 : Rat := ((47128437289951204261779305781391475748685982671954633245197305166107775994407591945711149201 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G031082E2AtanP6 : Rat := ((101844984710164587744810241446560185497740175926663610921995489708513817224095640097849329280791321216935599841 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G031082E2AtanH6_exact : hsum (-q11EdgeS005G031082E2AtanDown ^ 2) 6 0 = q11EdgeS005G031082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge8 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (-2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082E2AtanH5_exact : hsum (-q11EdgeS005G031082E2AtanDown ^ 2) 5 1 = q11EdgeS005G031082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge8 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (-2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2161009160638562641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH6)) = q11EdgeS005G031082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082E2AtanDown ^ 2) 5 0 q11EdgeS005G031082E2AtanH6 q11EdgeS005G031082E2AtanH5 q11EdgeS005G031082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a7a66adec13c7188 : q11EdgeS005G031082E2AtanH4 = N3.frac (4720598384465486389717) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanH4_exact : hsum (-q11EdgeS005G031082E2AtanDown ^ 2) 4 2 = q11EdgeS005G031082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge8 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (-2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E2AtanH4 = N3.frac (4720598384465486389717) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a7a66adec13c7188
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2161009160638562641 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-196455378239869331 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH5) = N3.frac (-196455378239869331) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-196455378239869331 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4720598384465486389717 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH5)) = N3.frac (4720598384465486389717) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4720598384465486389717 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4720598384465486389717 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH5)) = q11EdgeS005G031082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082E2AtanDown ^ 2) 4 1 q11EdgeS005G031082E2AtanH5 q11EdgeS005G031082E2AtanH4 q11EdgeS005G031082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0ebbbf4c79b2943f : q11EdgeS005G031082E2AtanH3 = N3.frac (200635297992307929664876835785644642854485565) (((63 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanH3_exact : hsum (-q11EdgeS005G031082E2AtanDown ^ 2) 3 3 = q11EdgeS005G031082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge8 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (-2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E2AtanH3 = N3.frac (200635297992307929664876835785644642854485565) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0ebbbf4c79b2943f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082E2AtanH4 = N3.frac (4720598384465486389717) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a7a66adec13c7188
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2161009160638562641 : Int) * (4720598384465486389717 : Int) * (((9 * 2 ^ 144 : Nat) : Int) : Int) = (-10201256352525515563518381170087242762597 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH4) = N3.frac (-10201256352525515563518381170087242762597) (((9 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 144 : Nat) : Int) + (-10201256352525515563518381170087242762597 : Int) * 7) * (((63 * 2 ^ 144 : Nat) : Int) : Int) = (200635297992307929664876835785644642854485565 : Int) * 7 * ((9 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH4)) = N3.frac (200635297992307929664876835785644642854485565) (((63 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (200635297992307929664876835785644642854485565 : Int) * ((63 * 2 ^ 144 : Nat) : Int) = (200635297992307929664876835785644642854485565 : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH4)) = q11EdgeS005G031082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082E2AtanDown ^ 2) 3 2 q11EdgeS005G031082E2AtanH4 q11EdgeS005G031082E2AtanH3 q11EdgeS005G031082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c869b21c63625cd4 : q11EdgeS005G031082E2AtanH2 = N3.frac (6632506501534558635712284620462954036755828628204186821616177698943) (((315 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanH2_exact : hsum (-q11EdgeS005G031082E2AtanDown ^ 2) 2 4 = q11EdgeS005G031082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge8 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (-2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E2AtanH2 = N3.frac (6632506501534558635712284620462954036755828628204186821616177698943) (((315 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c869b21c63625cd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082E2AtanH3 = N3.frac (200635297992307929664876835785644642854485565) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0ebbbf4c79b2943f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2161009160638562641 : Int) * (200635297992307929664876835785644642854485565 : Int) * (((63 * 2 ^ 216 : Nat) : Int) : Int) = (-433574716908825251310224721656639866912476406081437481082777165 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH3) = N3.frac (-433574716908825251310224721656639866912476406081437481082777165) (((63 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 216 : Nat) : Int) + (-433574716908825251310224721656639866912476406081437481082777165 : Int) * 5) * (((315 * 2 ^ 216 : Nat) : Int) : Int) = (6632506501534558635712284620462954036755828628204186821616177698943 : Int) * 5 * ((63 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH3)) = N3.frac (6632506501534558635712284620462954036755828628204186821616177698943) (((315 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (6632506501534558635712284620462954036755828628204186821616177698943 : Int) * ((315 * 2 ^ 216 : Nat) : Int) = (6632506501534558635712284620462954036755828628204186821616177698943 : Int) * ((315 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH3)) = q11EdgeS005G031082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082E2AtanDown ^ 2) 2 3 q11EdgeS005G031082E2AtanH3 q11EdgeS005G031082E2AtanH2 q11EdgeS005G031082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4ea91d4ce8c9cd8f : q11EdgeS005G031082E2AtanH1 = N3.frac (52204606915719786420178735126911650850050421004800198436175884255146075018678362085982417) (((315 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanH1_exact : hsum (-q11EdgeS005G031082E2AtanDown ^ 2) 1 5 = q11EdgeS005G031082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge8 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (-2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E2AtanH1 = N3.frac (52204606915719786420178735126911650850050421004800198436175884255146075018678362085982417) (((315 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4ea91d4ce8c9cd8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082E2AtanH2 = N3.frac (6632506501534558635712284620462954036755828628204186821616177698943) (((315 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c869b21c63625cd4
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2161009160638562641 : Int) * (6632506501534558635712284620462954036755828628204186821616177698943 : Int) * (((315 * 2 ^ 288 : Nat) : Int) : Int) = (-14332907307811006136400928504537360497474828921311895072833318635672167637642344988463 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((315 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH2) = N3.frac (-14332907307811006136400928504537360497474828921311895072833318635672167637642344988463) (((315 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 288 : Nat) : Int) + (-14332907307811006136400928504537360497474828921311895072833318635672167637642344988463 : Int) * 3) * (((315 * 2 ^ 288 : Nat) : Int) : Int) = (52204606915719786420178735126911650850050421004800198436175884255146075018678362085982417 : Int) * 3 * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH2)) = N3.frac (52204606915719786420178735126911650850050421004800198436175884255146075018678362085982417) (((315 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (52204606915719786420178735126911650850050421004800198436175884255146075018678362085982417 : Int) * ((315 * 2 ^ 288 : Nat) : Int) = (52204606915719786420178735126911650850050421004800198436175884255146075018678362085982417 : Int) * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH2)) = q11EdgeS005G031082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082E2AtanDown ^ 2) 1 4 q11EdgeS005G031082E2AtanH2 q11EdgeS005G031082E2AtanH1 q11EdgeS005G031082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_84f3fe72edd68e83 : q11EdgeS005G031082E2AtanH0 = N3.frac (739678098939985061067074669241962268514547641985927051548186275183008643923257772183998868401243022533780434143) (((315 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanH0_exact : hsum (-q11EdgeS005G031082E2AtanDown ^ 2) 0 6 = q11EdgeS005G031082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge8 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (-2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082E2AtanH0 = N3.frac (739678098939985061067074669241962268514547641985927051548186275183008643923257772183998868401243022533780434143) (((315 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_84f3fe72edd68e83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082E2AtanH1 = N3.frac (52204606915719786420178735126911650850050421004800198436175884255146075018678362085982417) (((315 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4ea91d4ce8c9cd8f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2161009160638562641 : Int) * (52204606915719786420178735126911650850050421004800198436175884255146075018678362085982417 : Int) * (((315 * 2 ^ 360 : Nat) : Int) : Int) = (-112814633772405718111718746678895108792360920193707724610380849637198987843887507066316089959118921279083297 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH1) = N3.frac (-112814633772405718111718746678895108792360920193707724610380849637198987843887507066316089959118921279083297) (((315 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 360 : Nat) : Int) + (-112814633772405718111718746678895108792360920193707724610380849637198987843887507066316089959118921279083297 : Int) * 1) * (((315 * 2 ^ 360 : Nat) : Int) : Int) = (739678098939985061067074669241962268514547641985927051548186275183008643923257772183998868401243022533780434143 : Int) * 1 * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH1)) = N3.frac (739678098939985061067074669241962268514547641985927051548186275183008643923257772183998868401243022533780434143) (((315 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (739678098939985061067074669241962268514547641985927051548186275183008643923257772183998868401243022533780434143 : Int) * ((315 * 2 ^ 360 : Nat) : Int) = (739678098939985061067074669241962268514547641985927051548186275183008643923257772183998868401243022533780434143 : Int) * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082E2AtanDown ^ 2)) * q11EdgeS005G031082E2AtanH1)) = q11EdgeS005G031082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082E2AtanDown ^ 2) 0 5 q11EdgeS005G031082E2AtanH1 q11EdgeS005G031082E2AtanH0 q11EdgeS005G031082E2AtanH1_exact hBridge33
theorem q11EdgeS005G031082E2AtanP0_exact : (q11EdgeS005G031082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G031082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a8d4a669e6f0d6d : q11EdgeS005G031082E2AtanP1 = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanP1_exact : (q11EdgeS005G031082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G031082E2AtanP1 = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6a8d4a669e6f0d6d
  have hBridge2 : q11EdgeS005G031082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge10 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2161009160638562641 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082E2AtanP0 * (q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2161009160638562641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (2161009160638562641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082E2AtanP0 * (q11EdgeS005G031082E2AtanDown ^ 2)) = q11EdgeS005G031082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E2AtanDown ^ 2) 0 q11EdgeS005G031082E2AtanP0 q11EdgeS005G031082E2AtanP1 q11EdgeS005G031082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b96a8fb6fe3e3c65 : q11EdgeS005G031082E2AtanP2 = N3.frac (4669960592363785033277345366480894881) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanP2_exact : (q11EdgeS005G031082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G031082E2AtanP2 = N3.frac (4669960592363785033277345366480894881) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b96a8fb6fe3e3c65
  have hBridge2 : q11EdgeS005G031082E2AtanP1 = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6a8d4a669e6f0d6d
  have hBridge3 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge10 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2161009160638562641 : Int) * (2161009160638562641 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (4669960592363785033277345366480894881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082E2AtanP1 * (q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (4669960592363785033277345366480894881) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4669960592363785033277345366480894881 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (4669960592363785033277345366480894881 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082E2AtanP1 * (q11EdgeS005G031082E2AtanDown ^ 2)) = q11EdgeS005G031082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E2AtanDown ^ 2) 1 q11EdgeS005G031082E2AtanP1 q11EdgeS005G031082E2AtanP2 q11EdgeS005G031082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4591fb97a0723e8e : q11EdgeS005G031082E2AtanP3 = N3.frac (10091827619919227878408991161054625345527263071254740721) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanP3_exact : (q11EdgeS005G031082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G031082E2AtanP3 = N3.frac (10091827619919227878408991161054625345527263071254740721) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_4591fb97a0723e8e
  have hBridge2 : q11EdgeS005G031082E2AtanP2 = N3.frac (4669960592363785033277345366480894881) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b96a8fb6fe3e3c65
  have hBridge3 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge10 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4669960592363785033277345366480894881 : Int) * (2161009160638562641 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (10091827619919227878408991161054625345527263071254740721 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082E2AtanP2 * (q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (10091827619919227878408991161054625345527263071254740721) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10091827619919227878408991161054625345527263071254740721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (10091827619919227878408991161054625345527263071254740721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082E2AtanP2 * (q11EdgeS005G031082E2AtanDown ^ 2)) = q11EdgeS005G031082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E2AtanDown ^ 2) 2 q11EdgeS005G031082E2AtanP2 q11EdgeS005G031082E2AtanP3 q11EdgeS005G031082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_158022a100211fd5 : q11EdgeS005G031082E2AtanP4 = N3.frac (21808531934230714002861562486115752906001278432616654035788202778572004161) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanP4_exact : (q11EdgeS005G031082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G031082E2AtanP4 = N3.frac (21808531934230714002861562486115752906001278432616654035788202778572004161) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_158022a100211fd5
  have hBridge2 : q11EdgeS005G031082E2AtanP3 = N3.frac (10091827619919227878408991161054625345527263071254740721) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_4591fb97a0723e8e
  have hBridge3 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge10 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10091827619919227878408991161054625345527263071254740721 : Int) * (2161009160638562641 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (21808531934230714002861562486115752906001278432616654035788202778572004161 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082E2AtanP3 * (q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (21808531934230714002861562486115752906001278432616654035788202778572004161) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21808531934230714002861562486115752906001278432616654035788202778572004161 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (21808531934230714002861562486115752906001278432616654035788202778572004161 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082E2AtanP3 * (q11EdgeS005G031082E2AtanDown ^ 2)) = q11EdgeS005G031082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E2AtanDown ^ 2) 3 q11EdgeS005G031082E2AtanP3 q11EdgeS005G031082E2AtanP4 q11EdgeS005G031082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2d98a9e42a2b0b5f : q11EdgeS005G031082E2AtanP5 = N3.frac (47128437289951204261779305781391475748685982671954633245197305166107775994407591945711149201) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanP5_exact : (q11EdgeS005G031082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G031082E2AtanP5 = N3.frac (47128437289951204261779305781391475748685982671954633245197305166107775994407591945711149201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2d98a9e42a2b0b5f
  have hBridge2 : q11EdgeS005G031082E2AtanP4 = N3.frac (21808531934230714002861562486115752906001278432616654035788202778572004161) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_158022a100211fd5
  have hBridge3 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge10 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21808531934230714002861562486115752906001278432616654035788202778572004161 : Int) * (2161009160638562641 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (47128437289951204261779305781391475748685982671954633245197305166107775994407591945711149201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082E2AtanP4 * (q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (47128437289951204261779305781391475748685982671954633245197305166107775994407591945711149201) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47128437289951204261779305781391475748685982671954633245197305166107775994407591945711149201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (47128437289951204261779305781391475748685982671954633245197305166107775994407591945711149201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082E2AtanP4 * (q11EdgeS005G031082E2AtanDown ^ 2)) = q11EdgeS005G031082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E2AtanDown ^ 2) 4 q11EdgeS005G031082E2AtanP4 q11EdgeS005G031082E2AtanP5 q11EdgeS005G031082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f3ea2983ef749ae0 : q11EdgeS005G031082E2AtanP6 = N3.frac (101844984710164587744810241446560185497740175926663610921995489708513817224095640097849329280791321216935599841) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanP6_exact : (q11EdgeS005G031082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G031082E2AtanP6 = N3.frac (101844984710164587744810241446560185497740175926663610921995489708513817224095640097849329280791321216935599841) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_f3ea2983ef749ae0
  have hBridge2 : q11EdgeS005G031082E2AtanP5 = N3.frac (47128437289951204261779305781391475748685982671954633245197305166107775994407591945711149201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2d98a9e42a2b0b5f
  have hBridge3 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1470037129 : Int) * (-1470037129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2161009160638562641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082E2AtanDown ^ 2) = (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanDown) := pow_two q11EdgeS005G031082E2AtanDown
  have hBridge10 : (q11EdgeS005G031082E2AtanDown ^ 2) = N3.frac (2161009160638562641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47128437289951204261779305781391475748685982671954633245197305166107775994407591945711149201 : Int) * (2161009160638562641 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (101844984710164587744810241446560185497740175926663610921995489708513817224095640097849329280791321216935599841 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082E2AtanP5 * (q11EdgeS005G031082E2AtanDown ^ 2)) = N3.frac (101844984710164587744810241446560185497740175926663610921995489708513817224095640097849329280791321216935599841) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101844984710164587744810241446560185497740175926663610921995489708513817224095640097849329280791321216935599841 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (101844984710164587744810241446560185497740175926663610921995489708513817224095640097849329280791321216935599841 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082E2AtanP5 * (q11EdgeS005G031082E2AtanDown ^ 2)) = q11EdgeS005G031082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082E2AtanDown ^ 2) 5 q11EdgeS005G031082E2AtanP5 q11EdgeS005G031082E2AtanP6 q11EdgeS005G031082E2AtanP5_exact hBridge19
def q11EdgeS005G031082E2AtanSeries : QI := ⟨((-66753509611025869765370547491200691671082609478447842084167933897880838663302311054543261103075803445279290412144054332902757214637543709341491 : Rat) / (4095 * 2 ^ 468)), ((-66753509608187349165920042256083671224024042394903673798782614274399532074484510216312758671289397255263935903599828712206408006895692822481101 : Rat) / (4095 * 2 ^ 468))⟩
def q11EdgeS005G031082E2AtanShifted : QI := ⟨((66549450630482300691980927362847605826646322308263405692392204091274736543869613347450930108620854519669663369225380378191092993518901846130798815101430336829 : Rat) / (390529632568359375 * 2 ^ 468)), ((66549450630753003111804810232993849010663506780119345648332191951107919904931792847052966950335865338301242515272669567751693291994258187332933928188293083843 : Rat) / (390529632568359375 * 2 ^ 468))⟩
def q11EdgeS005G031082E2AtanPositive : QI := ⟨((400983086871388516321159832055137936791666942913760685815182448537814428227969452311771360605116777654921072977513459434152809855312599155649828036730360499517 : Rat) / (390529632568359375 * 2 ^ 468)), ((400983086871659218742471917213279435084083867882267315055211517083654895317457982994195756389243970721563028299897179524199071416776785496170875246651811754691 : Rat) / (390529632568359375 * 2 ^ 468))⟩
def q11EdgeS005G031082E2AtanValue : QI := ⟨((-740634472399 : Rat) / 549755813888), ((-370317236199 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0cc07dd13b1eeaf3 : q11EdgeS005G031082E2AtanSeries.lo = N3.frac (-66753509611025869765370547491200691671082609478447842084167933897880838663302311054543261103075803445279290412144054332902757214637543709341491) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85c184c970b2b364 : q11EdgeS005G031082E2AtanSeries.hi = N3.frac (-66753509608187349165920042256083671224024042394903673798782614274399532074484510216312758671289397255263935903599828712206408006895692822481101) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanSeries_exact : atser q11EdgeS005G031082E2AtanRatio = q11EdgeS005G031082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082E2AtanRatio q11EdgeS005G031082E2AtanDown q11EdgeS005G031082E2AtanUp q11EdgeS005G031082E2AtanH0 q11EdgeS005G031082E2AtanP6 q11EdgeS005G031082E2AtanSeries
    q11EdgeS005G031082E2AtanDown_exact q11EdgeS005G031082E2AtanUp_exact q11EdgeS005G031082E2AtanH0_exact q11EdgeS005G031082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E2AtanDown = N3.frac (-1470037129) (68719476736) := by simp only [q11EdgeS005G031082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082E2AtanUp = N3.frac (-23520594063) (1099511627776) := by simp only [q11EdgeS005G031082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082E2AtanH0 = N3.frac (739678098939985061067074669241962268514547641985927051548186275183008643923257772183998868401243022533780434143) (((315 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_84f3fe72edd68e83
  have hBridge7 : q11EdgeS005G031082E2AtanP6 = N3.frac (101844984710164587744810241446560185497740175926663610921995489708513817224095640097849329280791321216935599841) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_f3ea2983ef749ae0
  have hInt8 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-1470037129 : Int) * 1 < (0 : Int) * 68719476736 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-1470037129 : Int) * (739678098939985061067074669241962268514547641985927051548186275183008643923257772183998868401243022533780434143 : Int) * (((315 * 2 ^ 396 : Nat) : Int) : Int) = (-1087354268949913582473932123201078819533452710358712061261330757127233976495129151748301756243812112876840894923949295447 : Int) * 68719476736 * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanH0) = N3.frac (-1087354268949913582473932123201078819533452710358712061261330757127233976495129151748301756243812112876840894923949295447) (((315 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G031082E2AtanDown) = N3.frac (1470037129) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1470037129) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1470037129 : Int) * (101844984710164587744810241446560185497740175926663610921995489708513817224095640097849329280791321216935599841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (149715908926379247685849431985898142014805404207187489148543292642052698728940304390859707090510108689860795368156496489 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G031082E2AtanDown) * q11EdgeS005G031082E2AtanP6) = N3.frac (149715908926379247685849431985898142014805404207187489148543292642052698728940304390859707090510108689860795368156496489) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (149715908926379247685849431985898142014805404207187489148543292642052698728940304390859707090510108689860795368156496489 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (149715908926379247685849431985898142014805404207187489148543292642052698728940304390859707090510108689860795368156496489 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G031082E2AtanDown) * q11EdgeS005G031082E2AtanP6) / (13 : Rat)) = N3.frac (149715908926379247685849431985898142014805404207187489148543292642052698728940304390859707090510108689860795368156496489) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-1087354268949913582473932123201078819533452710358712061261330757127233976495129151748301756243812112876840894923949295447 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (149715908926379247685849431985898142014805404207187489148543292642052698728940304390859707090510108689860795368156496489 : Int) * ((315 * 2 ^ 396 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (-66753509611025869765370547491200691671082609478447842084167933897880838663302311054543261103075803445279290412144054332902757214637543709341491 : Int) * ((315 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanH0) - (((-q11EdgeS005G031082E2AtanDown) * q11EdgeS005G031082E2AtanP6) / (13 : Rat))) = N3.frac (-66753509611025869765370547491200691671082609478447842084167933897880838663302311054543261103075803445279290412144054332902757214637543709341491) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-1087354268949913582473932123201078819533452710358712061261330757127233976495129151748301756243812112876840894923949295447 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (149715908926379247685849431985898142014805404207187489148543292642052698728940304390859707090510108689860795368156496489 : Int) * ((315 * 2 ^ 396 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (-66753509611025869765276226468577072745040524336296726254698606493230310545138728780178767902876571053513048796677032964428144913555605116553421 : Int) * ((315 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanH0) + (((-q11EdgeS005G031082E2AtanDown) * q11EdgeS005G031082E2AtanP6) / (13 : Rat))) = N3.frac (-66753509611025869765276226468577072745040524336296726254698606493230310545138728780178767902876571053513048796677032964428144913555605116553421) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-23520594063 : Int) * 68719476736 - (-1470037129 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge44 : (q11EdgeS005G031082E2AtanUp - q11EdgeS005G031082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-66753509611025869765276226468577072745040524336296726254698606493230310545138728780178767902876571053513048796677032964428144913555605116553421 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 468 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (-66753509608187349165920042256083671224024042394903673798782614274399532074484510216312758671289397255263935903599828712206408006895692822481101 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanH0) + (((-q11EdgeS005G031082E2AtanDown) * q11EdgeS005G031082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G031082E2AtanUp - q11EdgeS005G031082E2AtanDown)) = N3.frac (-66753509608187349165920042256083671224024042394903673798782614274399532074484510216312758671289397255263935903599828712206408006895692822481101) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G031082E2AtanSeries.lo = N3.frac (-66753509611025869765370547491200691671082609478447842084167933897880838663302311054543261103075803445279290412144054332902757214637543709341491) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0cc07dd13b1eeaf3
  have hBridge53 : q11EdgeS005G031082E2AtanSeries.hi = N3.frac (-66753509608187349165920042256083671224024042394903673798782614274399532074484510216312758671289397255263935903599828712206408006895692822481101) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_85c184c970b2b364
  have hInt54 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-66753509611025869765370547491200691671082609478447842084167933897880838663302311054543261103075803445279290412144054332902757214637543709341491 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (-66753509611025869765370547491200691671082609478447842084167933897880838663302311054543261103075803445279290412144054332902757214637543709341491 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanH0) - (((-q11EdgeS005G031082E2AtanDown) * q11EdgeS005G031082E2AtanP6) / (13 : Rat))) = q11EdgeS005G031082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-66753509608187349165920042256083671224024042394903673798782614274399532074484510216312758671289397255263935903599828712206408006895692822481101 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (-66753509608187349165920042256083671224024042394903673798782614274399532074484510216312758671289397255263935903599828712206408006895692822481101 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G031082E2AtanDown * q11EdgeS005G031082E2AtanH0) + (((-q11EdgeS005G031082E2AtanDown) * q11EdgeS005G031082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G031082E2AtanUp - q11EdgeS005G031082E2AtanDown)) = q11EdgeS005G031082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2c25e7897de309b9 : q11EdgeS005G031082E2AtanShifted.lo = N3.frac (66549450630482300691980927362847605826646322308263405692392204091274736543869613347450930108620854519669663369225380378191092993518901846130798815101430336829) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6a05d8b8fee64dc : q11EdgeS005G031082E2AtanShifted.hi = N3.frac (66549450630753003111804810232993849010663506780119345648332191951107919904931792847052966950335865338301242515272669567751693291994258187332933928188293083843) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanShifted_exact : atanS q11EdgeS005G031082E2AtanReduced = q11EdgeS005G031082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082E2AtanReduced q11EdgeS005G031082E2AtanRatio q11EdgeS005G031082E2AtanIndex q11EdgeS005G031082E2AtanSeries q11EdgeS005G031082E2AtanShifted
    q11EdgeS005G031082E2AtanIndex_exact q11EdgeS005G031082E2AtanRatio_exact q11EdgeS005G031082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082E2AtanSeries.lo = N3.frac (-66753509611025869765370547491200691671082609478447842084167933897880838663302311054543261103075803445279290412144054332902757214637543709341491) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0cc07dd13b1eeaf3
  have hBridge9 : q11EdgeS005G031082E2AtanSeries.hi = N3.frac (-66753509608187349165920042256083671224024042394903673798782614274399532074484510216312758671289397255263935903599828712206408006895692822481101) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_85c184c970b2b364
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) + (-66753509611025869765370547491200691671082609478447842084167933897880838663302311054543261103075803445279290412144054332902757214637543709341491 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) = (66549450630482300691980927362847605826646322308263405692392204091274736543869613347450930108620854519669663369225380378191092993518901846130798815101430336829 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G031082E2AtanSeries.lo) = N3.frac (66549450630482300691980927362847605826646322308263405692392204091274736543869613347450930108620854519669663369225380378191092993518901846130798815101430336829) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) + (-66753509608187349165920042256083671224024042394903673798782614274399532074484510216312758671289397255263935903599828712206408006895692822481101 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) = (66549450630753003111804810232993849010663506780119345648332191951107919904931792847052966950335865338301242515272669567751693291994258187332933928188293083843 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G031082E2AtanSeries.hi) = N3.frac (66549450630753003111804810232993849010663506780119345648332191951107919904931792847052966950335865338301242515272669567751693291994258187332933928188293083843) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082E2AtanShifted.lo = N3.frac (66549450630482300691980927362847605826646322308263405692392204091274736543869613347450930108620854519669663369225380378191092993518901846130798815101430336829) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2c25e7897de309b9
  have hBridge21 : q11EdgeS005G031082E2AtanShifted.hi = N3.frac (66549450630753003111804810232993849010663506780119345648332191951107919904931792847052966950335865338301242515272669567751693291994258187332933928188293083843) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a6a05d8b8fee64dc
  have hInt22 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (66549450630482300691980927362847605826646322308263405692392204091274736543869613347450930108620854519669663369225380378191092993518901846130798815101430336829 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) = (66549450630482300691980927362847605826646322308263405692392204091274736543869613347450930108620854519669663369225380378191092993518901846130798815101430336829 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G031082E2AtanSeries.lo) = q11EdgeS005G031082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (66549450630753003111804810232993849010663506780119345648332191951107919904931792847052966950335865338301242515272669567751693291994258187332933928188293083843 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) = (66549450630753003111804810232993849010663506780119345648332191951107919904931792847052966950335865338301242515272669567751693291994258187332933928188293083843 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G031082E2AtanSeries.hi) = q11EdgeS005G031082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_642c55b5512c4c4f : q11EdgeS005G031082E2AtanPositive.lo = N3.frac (400983086871388516321159832055137936791666942913760685815182448537814428227969452311771360605116777654921072977513459434152809855312599155649828036730360499517) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15855d6bd60c8e17 : q11EdgeS005G031082E2AtanPositive.hi = N3.frac (400983086871659218742471917213279435084083867882267315055211517083654895317457982994195756389243970721563028299897179524199071416776785496170875246651811754691) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G031082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082E2AtanPositive_exact : atanP q11EdgeS005G031082E2AtanMagnitude = q11EdgeS005G031082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082E2AtanMagnitude q11EdgeS005G031082E2AtanReduced q11EdgeS005G031082E2AtanShifted q11EdgeS005G031082E2AtanPositive
    q11EdgeS005G031082E2AtanReduced_exact q11EdgeS005G031082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E2AtanMagnitude = N3.frac (929107650307429516639) (211271702365625000000) := by simp only [q11EdgeS005G031082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 211271702365625000000 < (929107650307429516639 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G031082E2AtanShifted.lo = N3.frac (66549450630482300691980927362847605826646322308263405692392204091274736543869613347450930108620854519669663369225380378191092993518901846130798815101430336829) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2c25e7897de309b9
  have hBridge24 : q11EdgeS005G031082E2AtanShifted.hi = N3.frac (66549450630753003111804810232993849010663506780119345648332191951107919904931792847052966950335865338301242515272669567751693291994258187332933928188293083843) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a6a05d8b8fee64dc
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) - (66549450630753003111804810232993849010663506780119345648332191951107919904931792847052966950335865338301242515272669567751693291994258187332933928188293083843 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) = (400983086871388516321159832055137936791666942913760685815182448537814428227969452311771360605116777654921072977513459434152809855312599155649828036730360499517 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082E2AtanShifted.hi) = N3.frac (400983086871388516321159832055137936791666942913760685815182448537814428227969452311771360605116777654921072977513459434152809855312599155649828036730360499517) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) - (66549450630482300691980927362847605826646322308263405692392204091274736543869613347450930108620854519669663369225380378191092993518901846130798815101430336829 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) = (400983086871659218742471917213279435084083867882267315055211517083654895317457982994195756389243970721563028299897179524199071416776785496170875246651811754691 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082E2AtanShifted.lo) = N3.frac (400983086871659218742471917213279435084083867882267315055211517083654895317457982994195756389243970721563028299897179524199071416776785496170875246651811754691) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082E2AtanPositive.lo = N3.frac (400983086871388516321159832055137936791666942913760685815182448537814428227969452311771360605116777654921072977513459434152809855312599155649828036730360499517) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_642c55b5512c4c4f
  have hBridge46 : q11EdgeS005G031082E2AtanPositive.hi = N3.frac (400983086871659218742471917213279435084083867882267315055211517083654895317457982994195756389243970721563028299897179524199071416776785496170875246651811754691) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15855d6bd60c8e17
  have hInt47 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (400983086871388516321159832055137936791666942913760685815182448537814428227969452311771360605116777654921072977513459434152809855312599155649828036730360499517 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) = (400983086871388516321159832055137936791666942913760685815182448537814428227969452311771360605116777654921072977513459434152809855312599155649828036730360499517 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082E2AtanShifted.hi) = q11EdgeS005G031082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (400983086871659218742471917213279435084083867882267315055211517083654895317457982994195756389243970721563028299897179524199071416776785496170875246651811754691 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) = (400983086871659218742471917213279435084083867882267315055211517083654895317457982994195756389243970721563028299897179524199071416776785496170875246651811754691 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082E2AtanShifted.lo) = q11EdgeS005G031082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082E2AtanValue_exact : atanI q11EdgeS005G031082E2AtanArgument = q11EdgeS005G031082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082E2AtanArgument q11EdgeS005G031082E2AtanMagnitude q11EdgeS005G031082E2AtanPositive q11EdgeS005G031082E2AtanValue
    q11EdgeS005G031082E2AtanMagnitude_exact q11EdgeS005G031082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E2AtanArgument = N3.frac (-929107650307429516639) (211271702365625000000) := by simp only [q11EdgeS005G031082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-929107650307429516639 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082E2AtanPositive.lo = N3.frac (400983086871388516321159832055137936791666942913760685815182448537814428227969452311771360605116777654921072977513459434152809855312599155649828036730360499517) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_642c55b5512c4c4f
  have hBridge10 : q11EdgeS005G031082E2AtanPositive.hi = N3.frac (400983086871659218742471917213279435084083867882267315055211517083654895317457982994195756389243970721563028299897179524199071416776785496170875246651811754691) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15855d6bd60c8e17
  have hBridge11 : (-q11EdgeS005G031082E2AtanPositive.hi) = N3.frac (-400983086871659218742471917213279435084083867882267315055211517083654895317457982994195756389243970721563028299897179524199071416776785496170875246651811754691) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (400983086871659218742471917213279435084083867882267315055211517083654895317457982994195756389243970721563028299897179524199071416776785496170875246651811754691) (((390529632568359375 * 2 ^ 468 : Nat) : Int)))
  have hInt12 : 0 < ((390529632568359375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : (-1481268944798 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) ≤ (-400983086871659218742471917213279435084083867882267315055211517083654895317457982994195756389243970721563028299897179524199071416776785496170875246651811754691 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36924248528796929018608375952942674244364927742636266699136507689382305725588267851404975507830442345735198262977876569785149996415652847240963700167786102784 rfl
  have hInt14 : (-400983086871659218742471917213279435084083867882267315055211517083654895317457982994195756389243970721563028299897179524199071416776785496170875246651811754691 : Int) * 1099511627776 < ((-1481268944798 : Int)+1) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 260716209070254092661339723377195182573451209458820478986133728875089482756848181750670259759455737751397054334788123293997269370502048784759036299832213897215 rfl
  have hBridge15 : (rdn (-q11EdgeS005G031082E2AtanPositive.hi)) = N3.frac (-1481268944798) 1099511627776 := root129_rdn_cert (-1481268944798 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G031082E2AtanPositive.lo) = N3.frac (-400983086871388516321159832055137936791666942913760685815182448537814428227969452311771360605116777654921072977513459434152809855312599155649828036730360499517) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (400983086871388516321159832055137936791666942913760685815182448537814428227969452311771360605116777654921072977513459434152809855312599155649828036730360499517) (((390529632568359375 * 2 ^ 468 : Nat) : Int)))
  have hInt17 : 0 < ((390529632568359375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((-1481268944796 : Int)-1) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) < (-400983086871388516321159832055137936791666942913760685815182448537814428227969452311771360605116777654921072977513459434152809855312599155649828036730360499517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36924250829501213267549443053662426801730242092458495407999514700601947158119340908291692369861804938193870354330221294949727823179196984119010376770868215807 rfl
  have hInt19 : (-400983086871388516321159832055137936791666942913760685815182448537814428227969452311771360605116777654921072977513459434152809855312599155649828036730360499517 : Int) * 1099511627776 ≤ (-1481268944796 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 260716206769549808412398656276475430016085895108998250277270721863869841324317108693783542897424375158938382243435778568832691543738504647880989623229131784192 rfl
  have hBridge20 : (rup (-q11EdgeS005G031082E2AtanPositive.lo)) = N3.frac (-1481268944796) 1099511627776 := root129_rup_cert (-1481268944796 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082E2AtanValue.lo = N3.frac (-740634472399) (549755813888) := by simp only [q11EdgeS005G031082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G031082E2AtanValue.hi = N3.frac (-370317236199) (274877906944) := by simp only [q11EdgeS005G031082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1481268944798 : Int) * 549755813888 = (-740634472399 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G031082E2AtanPositive.hi)) = q11EdgeS005G031082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1481268944796 : Int) * 274877906944 = (-370317236199 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G031082E2AtanPositive.lo)) = q11EdgeS005G031082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G031082E2 : EV := ⟨⟨((-100429999885 : Rat) / 1099511627776), ((-100429999881 : Rat) / 1099511627776)⟩, ⟨((405950166019 : Rat) / 549755813888), ((811900332039 : Rat) / 1099511627776)⟩, ⟨((-740634472399 : Rat) / 549755813888), ((-370317236199 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G031082E2AtU_exact : edge q11EdgeS005G031082E2U q11EdgeS005G031082Y = q11EdgeS005G031082E2 := by
  refine q11Edge082_exact q11EdgeS005G031082E2U q11EdgeS005G031082Y q11EdgeS005G031082E2LogArgument q11EdgeS005G031082E2AtanArgument q11EdgeS005G031082E2LogValue q11EdgeS005G031082E2AtanValue q11EdgeS005G031082E2
    q11EdgeS005G031082E2LogArgument_exact q11EdgeS005G031082E2AtanArgument_exact q11EdgeS005G031082E2LogValue_exact q11EdgeS005G031082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082E2U = N3.frac (-929107650307429516639) (455325664616049445000) := by simp only [q11EdgeS005G031082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (455325664616049445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-929107650307429516639 : Int) * 1 < (0 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G031082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082E2LogValue.lo = N3.frac (405950166019) (274877906944) := by simp only [q11EdgeS005G031082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082E2LogValue.hi = N3.frac (811900332039) (549755813888) := by simp only [q11EdgeS005G031082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (405950166019 : Int) * (549755813888 : Int) = (405950166019 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.lo) = N3.frac (405950166019) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (811900332039 : Int) * (1099511627776 : Int) = (811900332039 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.hi) = N3.frac (811900332039) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082E2AtanValue.lo = N3.frac (-740634472399) (549755813888) := by simp only [q11EdgeS005G031082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082E2AtanValue.hi = N3.frac (-370317236199) (274877906944) := by simp only [q11EdgeS005G031082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((811900332039 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-287611295737 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.hi) - (1 : Rat)) = N3.frac (-287611295737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-929107650307429516639 : Int) * (-287611295737 : Int) * (500635862670181571326451384320000 : Int) = (267221855184079289678342391267943 : Int) * 455325664616049445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.hi) - (1 : Rat))) = N3.frac (267221855184079289678342391267943) (500635862670181571326451384320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (-740634472399 : Int) * (6257948283377269641580642304 : Int) = (-3911877645360080801722109375 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082E2AtanValue.lo) = N3.frac (-3911877645360080801722109375) (6257948283377269641580642304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((267221855184079289678342391267943 : Int) * 6257948283377269641580642304 + (-3911877645360080801722109375 : Int) * 500635862670181571326451384320000) * (500635862670181571326451384320000 : Int) = (-45728356444727174459426358732057 : Int) * 500635862670181571326451384320000 * 6257948283377269641580642304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082E2AtanValue.lo)) = N3.frac (-45728356444727174459426358732057) (500635862670181571326451384320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((405950166019 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-143805647869 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.lo) - (1 : Rat)) = N3.frac (-143805647869) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-929107650307429516639 : Int) * (-143805647869 : Int) * (250317931335090785663225692160000 : Int) = (133610927592504198664324910392291 : Int) * 455325664616049445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.lo) - (1 : Rat))) = N3.frac (133610927592504198664324910392291) (250317931335090785663225692160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3128974141688634820790321152 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (-370317236199 : Int) * (3128974141688634820790321152 : Int) = (-1955938822677399504581484375 : Int) * 91065132923209889 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082E2AtanValue.hi) = N3.frac (-1955938822677399504581484375) (3128974141688634820790321152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3128974141688634820790321152 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((133610927592504198664324910392291 : Int) * 3128974141688634820790321152 + (-1955938822677399504581484375 : Int) * 250317931335090785663225692160000) * (250317931335090785663225692160000 : Int) = (-22864178221687761702193839607709 : Int) * 250317931335090785663225692160000 * 3128974141688634820790321152 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082E2AtanValue.hi)) = N3.frac (-22864178221687761702193839607709) (250317931335090785663225692160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (500635862670181571326451384320000 : Nat) := by decide +kernel
  have hInt79 : (-100429999885 : Int) * 500635862670181571326451384320000 ≤ (-45728356444727174459426358732057 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-45728356444727174459426358732057 : Int) * 1099511627776 < ((-100429999885 : Int)+1) * 500635862670181571326451384320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082E2AtanValue.lo))) = N3.frac (-100429999885) 1099511627776 := root129_rdn_cert (-100429999885 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (250317931335090785663225692160000 : Nat) := by decide +kernel
  have hInt83 : ((-100429999881 : Int)-1) * 250317931335090785663225692160000 < (-22864178221687761702193839607709 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-22864178221687761702193839607709 : Int) * 1099511627776 ≤ (-100429999881 : Int) * 250317931335090785663225692160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082E2AtanValue.hi))) = N3.frac (-100429999881) 1099511627776 := root129_rup_cert (-100429999881 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082E2.g.lo = N3.frac (-100429999885) (1099511627776) := by simp only [q11EdgeS005G031082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-100429999885 : Int) * 1099511627776 = (-100429999885 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082E2AtanValue.lo))) = q11EdgeS005G031082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082E2.g.hi = N3.frac (-100429999881) (1099511627776) := by simp only [q11EdgeS005G031082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-100429999881 : Int) * 1099511627776 = (-100429999881 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082E2AtanValue.hi))) = q11EdgeS005G031082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082E2.l.lo = N3.frac (405950166019) (549755813888) := by simp only [q11EdgeS005G031082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (405950166019 : Int) * 549755813888 = (405950166019 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.lo) = q11EdgeS005G031082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082E2.l.hi = N3.frac (811900332039) (1099511627776) := by simp only [q11EdgeS005G031082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (811900332039 : Int) * 1099511627776 = (811900332039 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082E2LogValue.hi) = q11EdgeS005G031082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082E2.a.lo = N3.frac (-740634472399) (549755813888) := by simp only [q11EdgeS005G031082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-740634472399 : Int) * 549755813888 = (-740634472399 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082E2AtanValue.lo = q11EdgeS005G031082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082E2.a.hi = N3.frac (-370317236199) (274877906944) := by simp only [q11EdgeS005G031082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-370317236199 : Int) * 274877906944 = (-370317236199 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082E2AtanValue.hi = q11EdgeS005G031082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082E2_exact : edge (q11EdgeS005G031082X - 2) q11EdgeS005G031082Y = q11EdgeS005G031082E2 := by
  rw [q11EdgeS005G031082E2U_exact]
  exact q11EdgeS005G031082E2AtU_exact

end Li2Lean.P0.Q11Data
end
