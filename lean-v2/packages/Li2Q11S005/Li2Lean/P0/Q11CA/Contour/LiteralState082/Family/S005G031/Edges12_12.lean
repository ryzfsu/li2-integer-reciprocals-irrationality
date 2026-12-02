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

def q11EdgeS005G031082F03U : Rat := ((1575183505080842430861 : Rat) / 455325664616049445000)
def q11EdgeS005G031082F03LogArgument : Rat := ((2525838806899237588420417434862515565201321 : Rat) / 207321460858047141582429878684808025000000)
def q11EdgeS005G031082F03AtanArgument : Rat := ((1575183505080842430861 : Rat) / 211271702365625000000)
theorem q11EdgeS005G031082F03U_exact : q11EdgeS005G031082X + frequencyEdge 3 = q11EdgeS005G031082F03U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 2 + (7 : Int) * 455325664616049445000) * (455325664616049445000 : Int) = (1575183505080842430861 : Int) * 455325664616049445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X + frequencyEdge 3) = N3.frac (1575183505080842430861) (455325664616049445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082F03U = N3.frac (1575183505080842430861) (455325664616049445000) := by simp only [q11EdgeS005G031082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1575183505080842430861 : Int) * 455325664616049445000 = (1575183505080842430861 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X + frequencyEdge 3) = q11EdgeS005G031082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082F03LogArgument_exact : q11EdgeS005G031082F03U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082F03LogArgument := by
  have hBridge1 : q11EdgeS005G031082F03U = N3.frac (1575183505080842430861) (455325664616049445000) := by simp only [q11EdgeS005G031082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1575183505080842430861 : Int) * (1575183505080842430861 : Int) * (207321460858047141582429878684808025000000 : Int) = (2481203074678768352199235794237515565201321 : Int) * 455325664616049445000 * 455325664616049445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F03U * q11EdgeS005G031082F03U) = N3.frac (2481203074678768352199235794237515565201321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03U ^ 2) = (q11EdgeS005G031082F03U * q11EdgeS005G031082F03U) := pow_two q11EdgeS005G031082F03U
  have hBridge8 : (q11EdgeS005G031082F03U ^ 2) = N3.frac (2481203074678768352199235794237515565201321) (207321460858047141582429878684808025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2481203074678768352199235794237515565201321 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 207321460858047141582429878684808025000000) * (207321460858047141582429878684808025000000 : Int) = (2525838806899237588420417434862515565201321 : Int) * 207321460858047141582429878684808025000000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082F03U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (2525838806899237588420417434862515565201321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082F03LogArgument = N3.frac (2525838806899237588420417434862515565201321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2525838806899237588420417434862515565201321 : Int) * 207321460858047141582429878684808025000000 = (2525838806899237588420417434862515565201321 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082F03U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082F03AtanArgument_exact : q11EdgeS005G031082F03U / q11EdgeS005G031082Y = q11EdgeS005G031082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G031082F03U = N3.frac (1575183505080842430861) (455325664616049445000) := by simp only [q11EdgeS005G031082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1575183505080842430861 : Int) * 91065132923209889 * (211271702365625000000 : Int) = (1575183505080842430861 : Int) * 455325664616049445000 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F03U / q11EdgeS005G031082Y) = N3.frac (1575183505080842430861) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082F03AtanArgument = N3.frac (1575183505080842430861) (211271702365625000000) := by simp only [q11EdgeS005G031082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1575183505080842430861 : Int) * 211271702365625000000 = (1575183505080842430861 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082F03U / q11EdgeS005G031082Y) = q11EdgeS005G031082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082F03LogK : Int := 4
def q11EdgeS005G031082F03LogDown : Rat := ((837223123989 : Rat) / 1099511627776)
def q11EdgeS005G031082F03LogUp : Rat := ((418611561995 : Rat) / 549755813888)
def q11EdgeS005G031082F03LogY : Rat := ((-262288503787 : Rat) / 1936734751765)
theorem q11EdgeS005G031082F03LogK_exact : logRed q11EdgeS005G031082F03LogArgument = q11EdgeS005G031082F03LogK := by
  have hBridge1 : q11EdgeS005G031082F03LogArgument = N3.frac (2525838806899237588420417434862515565201321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207321460858047141582429878684808025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (103560371530837789862881364104311258133081 : Int) * 2525838806899237588420417434862515565201321 + (-1261696710928515734560647760537869950132175 : Int) * 207321460858047141582429878684808025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082F03LogArgument.num = (2525838806899237588420417434862515565201321 : Int) ∧ q11EdgeS005G031082F03LogArgument.den = (207321460858047141582429878684808025000000 : Nat) := N3.canonical hInt2 (103560371530837789862881364104311258133081) (-1261696710928515734560647760537869950132175) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2525838806899237588420417434862515565201321 := by decide +kernel
  have hInt6 : (2525838806899237588420417434862515565201321 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2525838806899237588420417434862515565201321 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 207321460858047141582429878684808025000000 := by decide +kernel
  have hInt9 : (207321460858047141582429878684808025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 207321460858047141582429878684808025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1658571686864377132659439029478464200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2525838806899237588420417434862515565201321 : Int) * 1 * (1658571686864377132659439029478464200000000 : Int) = (2525838806899237588420417434862515565201321 : Int) * 207321460858047141582429878684808025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082F03LogArgument / pow2z (3 : Int)) = N3.frac (2525838806899237588420417434862515565201321) (1658571686864377132659439029478464200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1658571686864377132659439029478464200000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 1658571686864377132659439029478464200000000 < (2525838806899237588420417434862515565201321 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G031082F03LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 137 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082F03LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2525838806899237588420417434862515565201321 : Int) - (Nat.log2 207321460858047141582429878684808025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G031082F03LogArgument (3) he hBridge42
theorem q11EdgeS005G031082F03LogDown_exact : rdn (q11EdgeS005G031082F03LogArgument / pow2z q11EdgeS005G031082F03LogK) = q11EdgeS005G031082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G031082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G031082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F03LogArgument = N3.frac (2525838806899237588420417434862515565201321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3317143373728754265318878058956928400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2525838806899237588420417434862515565201321 : Int) * 1 * (3317143373728754265318878058956928400000000 : Int) = (2525838806899237588420417434862515565201321 : Int) * 207321460858047141582429878684808025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F03LogArgument / pow2z q11EdgeS005G031082F03LogK) = N3.frac (2525838806899237588420417434862515565201321) (3317143373728754265318878058956928400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3317143373728754265318878058956928400000000 : Nat) := by decide +kernel
  have hInt17 : (837223123989 : Int) * 3317143373728754265318878058956928400000000 ≤ (2525838806899237588420417434862515565201321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2525838806899237588420417434862515565201321 : Int) * 1099511627776 < ((837223123989 : Int)+1) * 3317143373728754265318878058956928400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G031082F03LogArgument / pow2z q11EdgeS005G031082F03LogK)) = N3.frac (837223123989) 1099511627776 := root129_rdn_cert (837223123989 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082F03LogDown = N3.frac (837223123989) (1099511627776) := by simp only [q11EdgeS005G031082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (837223123989 : Int) * 1099511627776 = (837223123989 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G031082F03LogArgument / pow2z q11EdgeS005G031082F03LogK)) = q11EdgeS005G031082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082F03LogUp_exact : rup (q11EdgeS005G031082F03LogArgument / pow2z q11EdgeS005G031082F03LogK) = q11EdgeS005G031082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G031082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G031082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F03LogArgument = N3.frac (2525838806899237588420417434862515565201321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3317143373728754265318878058956928400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2525838806899237588420417434862515565201321 : Int) * 1 * (3317143373728754265318878058956928400000000 : Int) = (2525838806899237588420417434862515565201321 : Int) * 207321460858047141582429878684808025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F03LogArgument / pow2z q11EdgeS005G031082F03LogK) = N3.frac (2525838806899237588420417434862515565201321) (3317143373728754265318878058956928400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3317143373728754265318878058956928400000000 : Nat) := by decide +kernel
  have hInt17 : ((837223123990 : Int)-1) * 3317143373728754265318878058956928400000000 < (2525838806899237588420417434862515565201321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2525838806899237588420417434862515565201321 : Int) * 1099511627776 ≤ (837223123990 : Int) * 3317143373728754265318878058956928400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G031082F03LogArgument / pow2z q11EdgeS005G031082F03LogK)) = N3.frac (837223123990) 1099511627776 := root129_rup_cert (837223123990 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082F03LogUp = N3.frac (418611561995) (549755813888) := by simp only [q11EdgeS005G031082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (837223123990 : Int) * 549755813888 = (418611561995 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G031082F03LogArgument / pow2z q11EdgeS005G031082F03LogK)) = q11EdgeS005G031082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082F03LogY_exact : logCoordinate q11EdgeS005G031082F03LogDown = q11EdgeS005G031082F03LogY := by
  have hBridge1 : q11EdgeS005G031082F03LogDown = N3.frac (837223123989) (1099511627776) := by simp only [q11EdgeS005G031082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((837223123989 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-262288503787 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082F03LogDown - (1 : Rat)) = N3.frac (-262288503787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((837223123989 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1936734751765 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082F03LogDown + (1 : Rat)) = N3.frac (1936734751765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-262288503787 : Int) * 1099511627776 * (1936734751765 : Int) = (-262288503787 : Int) * 1099511627776 * (1936734751765 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082F03LogDown - (1 : Rat)) / (q11EdgeS005G031082F03LogDown + (1 : Rat))) = N3.frac (-262288503787) (1936734751765) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082F03LogDown = ((q11EdgeS005G031082F03LogDown - (1 : Rat)) / (q11EdgeS005G031082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082F03LogDown = N3.frac (-262288503787) (1936734751765) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-262288503787 : Int) * 1936734751765 = (-262288503787 : Int) * 1936734751765 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082F03LogDown = q11EdgeS005G031082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082F03LogH0 : Rat := ((517739301039348548274652924672716121692666461329963339706283615237043500231090772479235434986356289481718374817069690960470812 : Rat) / 514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125)
def q11EdgeS005G031082F03LogH1 : Rat := ((46236935601034493765182355858756699479861733812045494067986675711120257509564807494382126079003134823 : Rat) / 137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125)
def q11EdgeS005G031082F03LogH2 : Rat := ((7411702322780534412614431560606043653475944008049782046859721188862826490592 : Rat) / 36572454383309670026467743040101951311845648546096743320816245590204384328125)
def q11EdgeS005G031082F03LogH3 : Rat := ((1413054434599794683830291145850050618329767944506943 : Rat) / 9750206553752207831923733276735582114458216247833125)
def q11EdgeS005G031082F03LogH4 : Rat := ((41879513818606005896839796 : Rat) / 371343208370729380890907275)
def q11EdgeS005G031082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082F03LogP1 : Rat := ((68795259218823113341369 : Rat) / 3750941498694236170615225)
def q11EdgeS005G031082F03LogP2 : Rat := ((4732787690985066562895226471551623639926794161 : Rat) / 14069562126626562528028475146804591795755001800625)
def q11EdgeS005G031082F03LogP3 : Rat := ((325593356028972956651678198062875017033199335805961099758412988946409 : Rat) / 52774104449220303068496021702888818631811902663920264532202374589039515625)
def q11EdgeS005G031082F03LogP4 : Rat := ((22399279327939757906372633341977534295003975657057352302003854874316957119248491174863693921 : Rat) / 197952578435004560704233075351557783008824724967368776505544723630802378066056229462696992250390625)
def q11EdgeS005G031082F03LogP5 : Rat := ((1540964227680441620708948347711669426645818013171514934875323831413258472691608075846134507269359577344440403117849 : Rat) / 742508541225384342580895481823833981111328633681439929978388796758562679147835785864271668024287963564274875561152822265625)
def q11EdgeS005G031082F03LogP6 : Rat := ((106011033490209540379764287295788375550747470358547707945438186004704962139154434178042267273285794028462792585465561289607900015873995281 : Rat) / 2785106100417214187895537034820439481849045270559002941037705796669909342003203742650057499184060768442190300783318458576583537837738467734619140625)
theorem q11EdgeS005G031082F03LogH6_exact : hsum (q11EdgeS005G031082F03LogY ^ 2) 6 0 = q11EdgeS005G031082F03LogH6 := by
  have hBridge1 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge8 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082F03LogH5_exact : hsum (q11EdgeS005G031082F03LogY ^ 2) 5 1 = q11EdgeS005G031082F03LogH5 := by
  have hBridge1 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge8 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68795259218823113341369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3750941498694236170615225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH6)) = q11EdgeS005G031082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F03LogY ^ 2) 5 0 q11EdgeS005G031082F03LogH6 q11EdgeS005G031082F03LogH5 q11EdgeS005G031082F03LogH6_exact hBridge32
theorem q11EdgeS005G031082F03LogH4_exact : hsum (q11EdgeS005G031082F03LogY ^ 2) 4 2 = q11EdgeS005G031082F03LogH4 := by
  have hBridge1 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge8 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F03LogH4 = N3.frac (41879513818606005896839796) (371343208370729380890907275) := by simp only [q11EdgeS005G031082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41260356485636597876767475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68795259218823113341369 : Int) * (1 : Int) * (41260356485636597876767475 : Int) = (68795259218823113341369 : Int) * 3750941498694236170615225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH5) = N3.frac (68795259218823113341369) (41260356485636597876767475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41260356485636597876767475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (371343208370729380890907275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41260356485636597876767475 + (68795259218823113341369 : Int) * 9) * (371343208370729380890907275 : Int) = (41879513818606005896839796 : Int) * 9 * 41260356485636597876767475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH5)) = N3.frac (41879513818606005896839796) (371343208370729380890907275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (371343208370729380890907275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (371343208370729380890907275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41879513818606005896839796 : Int) * 371343208370729380890907275 = (41879513818606005896839796 : Int) * 371343208370729380890907275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH5)) = q11EdgeS005G031082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F03LogY ^ 2) 4 1 q11EdgeS005G031082F03LogH5 q11EdgeS005G031082F03LogH4 q11EdgeS005G031082F03LogH5_exact hBridge32
theorem q11EdgeS005G031082F03LogH3_exact : hsum (q11EdgeS005G031082F03LogY ^ 2) 3 3 = q11EdgeS005G031082F03LogH3 := by
  have hBridge1 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge8 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F03LogH3 = N3.frac (1413054434599794683830291145850050618329767944506943) (9750206553752207831923733276735582114458216247833125) := by simp only [q11EdgeS005G031082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F03LogH4 = N3.frac (41879513818606005896839796) (371343208370729380890907275) := by simp only [q11EdgeS005G031082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (371343208370729380890907275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1392886650536029690274819039533654587779745178261875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68795259218823113341369 : Int) * (41879513818606005896839796 : Int) * (1392886650536029690274819039533654587779745178261875 : Int) = (2881112009109284793638872330913718650003252320724 : Int) * 3750941498694236170615225 * 371343208370729380890907275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH4) = N3.frac (2881112009109284793638872330913718650003252320724) (1392886650536029690274819039533654587779745178261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1392886650536029690274819039533654587779745178261875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9750206553752207831923733276735582114458216247833125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1392886650536029690274819039533654587779745178261875 + (2881112009109284793638872330913718650003252320724 : Int) * 7) * (9750206553752207831923733276735582114458216247833125 : Int) = (1413054434599794683830291145850050618329767944506943 : Int) * 7 * 1392886650536029690274819039533654587779745178261875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH4)) = N3.frac (1413054434599794683830291145850050618329767944506943) (9750206553752207831923733276735582114458216247833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9750206553752207831923733276735582114458216247833125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9750206553752207831923733276735582114458216247833125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1413054434599794683830291145850050618329767944506943 : Int) * 9750206553752207831923733276735582114458216247833125 = (1413054434599794683830291145850050618329767944506943 : Int) * 9750206553752207831923733276735582114458216247833125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH4)) = q11EdgeS005G031082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F03LogY ^ 2) 3 2 q11EdgeS005G031082F03LogH4 q11EdgeS005G031082F03LogH3 q11EdgeS005G031082F03LogH4_exact hBridge32
theorem q11EdgeS005G031082F03LogH2_exact : hsum (q11EdgeS005G031082F03LogY ^ 2) 2 4 = q11EdgeS005G031082F03LogH2 := by
  have hBridge1 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge8 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F03LogH2 = N3.frac (7411702322780534412614431560606043653475944008049782046859721188862826490592) (36572454383309670026467743040101951311845648546096743320816245590204384328125) := by simp only [q11EdgeS005G031082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F03LogH3 = N3.frac (1413054434599794683830291145850050618329767944506943) (9750206553752207831923733276735582114458216247833125) := by simp only [q11EdgeS005G031082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9750206553752207831923733276735582114458216247833125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (36572454383309670026467743040101951311845648546096743320816245590204384328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68795259218823113341369 : Int) * (1413054434599794683830291145850050618329767944506943 : Int) * (36572454383309670026467743040101951311845648546096743320816245590204384328125 : Int) = (97211446118600407320882952585653391106814298830433382696472070821949624967 : Int) * 3750941498694236170615225 * 9750206553752207831923733276735582114458216247833125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH3) = N3.frac (97211446118600407320882952585653391106814298830433382696472070821949624967) (36572454383309670026467743040101951311845648546096743320816245590204384328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36572454383309670026467743040101951311845648546096743320816245590204384328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (36572454383309670026467743040101951311845648546096743320816245590204384328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 36572454383309670026467743040101951311845648546096743320816245590204384328125 + (97211446118600407320882952585653391106814298830433382696472070821949624967 : Int) * 5) * (36572454383309670026467743040101951311845648546096743320816245590204384328125 : Int) = (7411702322780534412614431560606043653475944008049782046859721188862826490592 : Int) * 5 * 36572454383309670026467743040101951311845648546096743320816245590204384328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH3)) = N3.frac (7411702322780534412614431560606043653475944008049782046859721188862826490592) (36572454383309670026467743040101951311845648546096743320816245590204384328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36572454383309670026467743040101951311845648546096743320816245590204384328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (36572454383309670026467743040101951311845648546096743320816245590204384328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7411702322780534412614431560606043653475944008049782046859721188862826490592 : Int) * 36572454383309670026467743040101951311845648546096743320816245590204384328125 = (7411702322780534412614431560606043653475944008049782046859721188862826490592 : Int) * 36572454383309670026467743040101951311845648546096743320816245590204384328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH3)) = q11EdgeS005G031082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F03LogY ^ 2) 2 3 q11EdgeS005G031082F03LogH3 q11EdgeS005G031082F03LogH2 q11EdgeS005G031082F03LogH3_exact hBridge32
theorem q11EdgeS005G031082F03LogH1_exact : hsum (q11EdgeS005G031082F03LogY ^ 2) 1 5 = q11EdgeS005G031082F03LogH1 := by
  have hBridge1 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge8 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F03LogH1 = N3.frac (46236935601034493765182355858756699479861733812045494067986675711120257509564807494382126079003134823) (137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125) := by simp only [q11EdgeS005G031082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F03LogH2 = N3.frac (7411702322780534412614431560606043653475944008049782046859721188862826490592) (36572454383309670026467743040101951311845648546096743320816245590204384328125) := by simp only [q11EdgeS005G031082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36572454383309670026467743040101951311845648546096743320816245590204384328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68795259218823113341369 : Int) * (7411702322780534412614431560606043653475944008049782046859721188862826490592 : Int) * (137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 : Int) = (509889982548440242504515452546851604823222344583306695205844552404908176305818488499120869162900448 : Int) * 3750941498694236170615225 * 36572454383309670026467743040101951311845648546096743320816245590204384328125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH2) = N3.frac (509889982548440242504515452546851604823222344583306695205844552404908176305818488499120869162900448) (137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 + (509889982548440242504515452546851604823222344583306695205844552404908176305818488499120869162900448 : Int) * 3) * (137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 : Int) = (46236935601034493765182355858756699479861733812045494067986675711120257509564807494382126079003134823 : Int) * 3 * 137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH2)) = N3.frac (46236935601034493765182355858756699479861733812045494067986675711120257509564807494382126079003134823) (137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46236935601034493765182355858756699479861733812045494067986675711120257509564807494382126079003134823 : Int) * 137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 = (46236935601034493765182355858756699479861733812045494067986675711120257509564807494382126079003134823 : Int) * 137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH2)) = q11EdgeS005G031082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F03LogY ^ 2) 1 4 q11EdgeS005G031082F03LogH2 q11EdgeS005G031082F03LogH1 q11EdgeS005G031082F03LogH2_exact hBridge32
theorem q11EdgeS005G031082F03LogH0_exact : hsum (q11EdgeS005G031082F03LogY ^ 2) 0 6 = q11EdgeS005G031082F03LogH0 := by
  have hBridge1 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge8 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F03LogH0 = N3.frac (517739301039348548274652924672716121692666461329963339706283615237043500231090772479235434986356289481718374817069690960470812) (514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125) := by simp only [q11EdgeS005G031082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F03LogH1 = N3.frac (46236935601034493765182355858756699479861733812045494067986675711120257509564807494382126079003134823) (137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125) := by simp only [q11EdgeS005G031082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68795259218823113341369 : Int) * (46236935601034493765182355858756699479861733812045494067986675711120257509564807494382126079003134823 : Int) * (514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 : Int) = (3180881970157198866092355768799172782515718188725468231260179083359563581640572875295169045524730731675886053190785130392687 : Int) * 3750941498694236170615225 * 137181136855458160568033521218629543625115534402386562118342493476146047999776967017649015629520703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH1) = N3.frac (3180881970157198866092355768799172782515718188725468231260179083359563581640572875295169045524730731675886053190785130392687) (514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 + (3180881970157198866092355768799172782515718188725468231260179083359563581640572875295169045524730731675886053190785130392687 : Int) * 1) * (514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 : Int) = (517739301039348548274652924672716121692666461329963339706283615237043500231090772479235434986356289481718374817069690960470812 : Int) * 1 * 514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH1)) = N3.frac (517739301039348548274652924672716121692666461329963339706283615237043500231090772479235434986356289481718374817069690960470812) (514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (517739301039348548274652924672716121692666461329963339706283615237043500231090772479235434986356289481718374817069690960470812 : Int) * 514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 = (517739301039348548274652924672716121692666461329963339706283615237043500231090772479235434986356289481718374817069690960470812 : Int) * 514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082F03LogY ^ 2) * q11EdgeS005G031082F03LogH1)) = q11EdgeS005G031082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F03LogY ^ 2) 0 5 q11EdgeS005G031082F03LogH1 q11EdgeS005G031082F03LogH0 q11EdgeS005G031082F03LogH1_exact hBridge32
theorem q11EdgeS005G031082F03LogP0_exact : (q11EdgeS005G031082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082F03LogP0 := by
  have hBridge1 : q11EdgeS005G031082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082F03LogP1_exact : (q11EdgeS005G031082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082F03LogP1 := by
  have hBridge1 : q11EdgeS005G031082F03LogP1 = N3.frac (68795259218823113341369) (3750941498694236170615225) := by simp only [q11EdgeS005G031082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge10 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (68795259218823113341369 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1 * 3750941498694236170615225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F03LogP0 * (q11EdgeS005G031082F03LogY ^ 2)) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68795259218823113341369 : Int) * 3750941498694236170615225 = (68795259218823113341369 : Int) * 3750941498694236170615225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F03LogP0 * (q11EdgeS005G031082F03LogY ^ 2)) = q11EdgeS005G031082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F03LogY ^ 2) 0 q11EdgeS005G031082F03LogP0 q11EdgeS005G031082F03LogP1 q11EdgeS005G031082F03LogP0_exact hBridge19
theorem q11EdgeS005G031082F03LogP2_exact : (q11EdgeS005G031082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082F03LogP2 := by
  have hBridge1 : q11EdgeS005G031082F03LogP2 = N3.frac (4732787690985066562895226471551623639926794161) (14069562126626562528028475146804591795755001800625) := by simp only [q11EdgeS005G031082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F03LogP1 = N3.frac (68795259218823113341369) (3750941498694236170615225) := by simp only [q11EdgeS005G031082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge10 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge9.trans hBridge8
  have hInt11 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14069562126626562528028475146804591795755001800625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68795259218823113341369 : Int) * (68795259218823113341369 : Int) * (14069562126626562528028475146804591795755001800625 : Int) = (4732787690985066562895226471551623639926794161 : Int) * 3750941498694236170615225 * 3750941498694236170615225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F03LogP1 * (q11EdgeS005G031082F03LogY ^ 2)) = N3.frac (4732787690985066562895226471551623639926794161) (14069562126626562528028475146804591795755001800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14069562126626562528028475146804591795755001800625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14069562126626562528028475146804591795755001800625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4732787690985066562895226471551623639926794161 : Int) * 14069562126626562528028475146804591795755001800625 = (4732787690985066562895226471551623639926794161 : Int) * 14069562126626562528028475146804591795755001800625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F03LogP1 * (q11EdgeS005G031082F03LogY ^ 2)) = q11EdgeS005G031082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F03LogY ^ 2) 1 q11EdgeS005G031082F03LogP1 q11EdgeS005G031082F03LogP2 q11EdgeS005G031082F03LogP1_exact hBridge19
theorem q11EdgeS005G031082F03LogP3_exact : (q11EdgeS005G031082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082F03LogP3 := by
  have hBridge1 : q11EdgeS005G031082F03LogP3 = N3.frac (325593356028972956651678198062875017033199335805961099758412988946409) (52774104449220303068496021702888818631811902663920264532202374589039515625) := by simp only [q11EdgeS005G031082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F03LogP2 = N3.frac (4732787690985066562895226471551623639926794161) (14069562126626562528028475146804591795755001800625) := by simp only [q11EdgeS005G031082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge10 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge9.trans hBridge8
  have hInt11 : (14069562126626562528028475146804591795755001800625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52774104449220303068496021702888818631811902663920264532202374589039515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4732787690985066562895226471551623639926794161 : Int) * (68795259218823113341369 : Int) * (52774104449220303068496021702888818631811902663920264532202374589039515625 : Int) = (325593356028972956651678198062875017033199335805961099758412988946409 : Int) * 14069562126626562528028475146804591795755001800625 * 3750941498694236170615225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F03LogP2 * (q11EdgeS005G031082F03LogY ^ 2)) = N3.frac (325593356028972956651678198062875017033199335805961099758412988946409) (52774104449220303068496021702888818631811902663920264532202374589039515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52774104449220303068496021702888818631811902663920264532202374589039515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (52774104449220303068496021702888818631811902663920264532202374589039515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (325593356028972956651678198062875017033199335805961099758412988946409 : Int) * 52774104449220303068496021702888818631811902663920264532202374589039515625 = (325593356028972956651678198062875017033199335805961099758412988946409 : Int) * 52774104449220303068496021702888818631811902663920264532202374589039515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F03LogP2 * (q11EdgeS005G031082F03LogY ^ 2)) = q11EdgeS005G031082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F03LogY ^ 2) 2 q11EdgeS005G031082F03LogP2 q11EdgeS005G031082F03LogP3 q11EdgeS005G031082F03LogP2_exact hBridge19
theorem q11EdgeS005G031082F03LogP4_exact : (q11EdgeS005G031082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082F03LogP4 := by
  have hBridge1 : q11EdgeS005G031082F03LogP4 = N3.frac (22399279327939757906372633341977534295003975657057352302003854874316957119248491174863693921) (197952578435004560704233075351557783008824724967368776505544723630802378066056229462696992250390625) := by simp only [q11EdgeS005G031082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F03LogP3 = N3.frac (325593356028972956651678198062875017033199335805961099758412988946409) (52774104449220303068496021702888818631811902663920264532202374589039515625) := by simp only [q11EdgeS005G031082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge10 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge9.trans hBridge8
  have hInt11 : (52774104449220303068496021702888818631811902663920264532202374589039515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (197952578435004560704233075351557783008824724967368776505544723630802378066056229462696992250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (325593356028972956651678198062875017033199335805961099758412988946409 : Int) * (68795259218823113341369 : Int) * (197952578435004560704233075351557783008824724967368776505544723630802378066056229462696992250390625 : Int) = (22399279327939757906372633341977534295003975657057352302003854874316957119248491174863693921 : Int) * 52774104449220303068496021702888818631811902663920264532202374589039515625 * 3750941498694236170615225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F03LogP3 * (q11EdgeS005G031082F03LogY ^ 2)) = N3.frac (22399279327939757906372633341977534295003975657057352302003854874316957119248491174863693921) (197952578435004560704233075351557783008824724967368776505544723630802378066056229462696992250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (197952578435004560704233075351557783008824724967368776505544723630802378066056229462696992250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (197952578435004560704233075351557783008824724967368776505544723630802378066056229462696992250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22399279327939757906372633341977534295003975657057352302003854874316957119248491174863693921 : Int) * 197952578435004560704233075351557783008824724967368776505544723630802378066056229462696992250390625 = (22399279327939757906372633341977534295003975657057352302003854874316957119248491174863693921 : Int) * 197952578435004560704233075351557783008824724967368776505544723630802378066056229462696992250390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F03LogP3 * (q11EdgeS005G031082F03LogY ^ 2)) = q11EdgeS005G031082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F03LogY ^ 2) 3 q11EdgeS005G031082F03LogP3 q11EdgeS005G031082F03LogP4 q11EdgeS005G031082F03LogP3_exact hBridge19
theorem q11EdgeS005G031082F03LogP5_exact : (q11EdgeS005G031082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082F03LogP5 := by
  have hBridge1 : q11EdgeS005G031082F03LogP5 = N3.frac (1540964227680441620708948347711669426645818013171514934875323831413258472691608075846134507269359577344440403117849) (742508541225384342580895481823833981111328633681439929978388796758562679147835785864271668024287963564274875561152822265625) := by simp only [q11EdgeS005G031082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F03LogP4 = N3.frac (22399279327939757906372633341977534295003975657057352302003854874316957119248491174863693921) (197952578435004560704233075351557783008824724967368776505544723630802378066056229462696992250390625) := by simp only [q11EdgeS005G031082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge10 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge9.trans hBridge8
  have hInt11 : (197952578435004560704233075351557783008824724967368776505544723630802378066056229462696992250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (742508541225384342580895481823833981111328633681439929978388796758562679147835785864271668024287963564274875561152822265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22399279327939757906372633341977534295003975657057352302003854874316957119248491174863693921 : Int) * (68795259218823113341369 : Int) * (742508541225384342580895481823833981111328633681439929978388796758562679147835785864271668024287963564274875561152822265625 : Int) = (1540964227680441620708948347711669426645818013171514934875323831413258472691608075846134507269359577344440403117849 : Int) * 197952578435004560704233075351557783008824724967368776505544723630802378066056229462696992250390625 * 3750941498694236170615225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F03LogP4 * (q11EdgeS005G031082F03LogY ^ 2)) = N3.frac (1540964227680441620708948347711669426645818013171514934875323831413258472691608075846134507269359577344440403117849) (742508541225384342580895481823833981111328633681439929978388796758562679147835785864271668024287963564274875561152822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (742508541225384342580895481823833981111328633681439929978388796758562679147835785864271668024287963564274875561152822265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (742508541225384342580895481823833981111328633681439929978388796758562679147835785864271668024287963564274875561152822265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1540964227680441620708948347711669426645818013171514934875323831413258472691608075846134507269359577344440403117849 : Int) * 742508541225384342580895481823833981111328633681439929978388796758562679147835785864271668024287963564274875561152822265625 = (1540964227680441620708948347711669426645818013171514934875323831413258472691608075846134507269359577344440403117849 : Int) * 742508541225384342580895481823833981111328633681439929978388796758562679147835785864271668024287963564274875561152822265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F03LogP4 * (q11EdgeS005G031082F03LogY ^ 2)) = q11EdgeS005G031082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F03LogY ^ 2) 4 q11EdgeS005G031082F03LogP4 q11EdgeS005G031082F03LogP5 q11EdgeS005G031082F03LogP4_exact hBridge19
theorem q11EdgeS005G031082F03LogP6_exact : (q11EdgeS005G031082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082F03LogP6 := by
  have hBridge1 : q11EdgeS005G031082F03LogP6 = N3.frac (106011033490209540379764287295788375550747470358547707945438186004704962139154434178042267273285794028462792585465561289607900015873995281) (2785106100417214187895537034820439481849045270559002941037705796669909342003203742650057499184060768442190300783318458576583537837738467734619140625) := by simp only [q11EdgeS005G031082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F03LogP5 = N3.frac (1540964227680441620708948347711669426645818013171514934875323831413258472691608075846134507269359577344440403117849) (742508541225384342580895481823833981111328633681439929978388796758562679147835785864271668024287963564274875561152822265625) := by simp only [q11EdgeS005G031082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge10 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge9.trans hBridge8
  have hInt11 : (742508541225384342580895481823833981111328633681439929978388796758562679147835785864271668024287963564274875561152822265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2785106100417214187895537034820439481849045270559002941037705796669909342003203742650057499184060768442190300783318458576583537837738467734619140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1540964227680441620708948347711669426645818013171514934875323831413258472691608075846134507269359577344440403117849 : Int) * (68795259218823113341369 : Int) * (2785106100417214187895537034820439481849045270559002941037705796669909342003203742650057499184060768442190300783318458576583537837738467734619140625 : Int) = (106011033490209540379764287295788375550747470358547707945438186004704962139154434178042267273285794028462792585465561289607900015873995281 : Int) * 742508541225384342580895481823833981111328633681439929978388796758562679147835785864271668024287963564274875561152822265625 * 3750941498694236170615225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F03LogP5 * (q11EdgeS005G031082F03LogY ^ 2)) = N3.frac (106011033490209540379764287295788375550747470358547707945438186004704962139154434178042267273285794028462792585465561289607900015873995281) (2785106100417214187895537034820439481849045270559002941037705796669909342003203742650057499184060768442190300783318458576583537837738467734619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2785106100417214187895537034820439481849045270559002941037705796669909342003203742650057499184060768442190300783318458576583537837738467734619140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2785106100417214187895537034820439481849045270559002941037705796669909342003203742650057499184060768442190300783318458576583537837738467734619140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (106011033490209540379764287295788375550747470358547707945438186004704962139154434178042267273285794028462792585465561289607900015873995281 : Int) * 2785106100417214187895537034820439481849045270559002941037705796669909342003203742650057499184060768442190300783318458576583537837738467734619140625 = (106011033490209540379764287295788375550747470358547707945438186004704962139154434178042267273285794028462792585465561289607900015873995281 : Int) * 2785106100417214187895537034820439481849045270559002941037705796669909342003203742650057499184060768442190300783318458576583537837738467734619140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F03LogP5 * (q11EdgeS005G031082F03LogY ^ 2)) = q11EdgeS005G031082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F03LogY ^ 2) 5 q11EdgeS005G031082F03LogP5 q11EdgeS005G031082F03LogP6 q11EdgeS005G031082F03LogP5_exact hBridge19
def q11EdgeS005G031082F03LogPositive : QI := ⟨((2748842783495 : Rat) / 1099511627776), ((2748842783521 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G031082F03LogPositive_exact : logPos q11EdgeS005G031082F03LogArgument q11EdgeS005G031082F03LogK = q11EdgeS005G031082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082F03LogArgument q11EdgeS005G031082F03LogK q11EdgeS005G031082F03LogDown q11EdgeS005G031082F03LogUp q11EdgeS005G031082F03LogY q11EdgeS005G031082F03LogH0 q11EdgeS005G031082F03LogP6 q11EdgeS005G031082F03LogPositive
    q11EdgeS005G031082F03LogDown_exact q11EdgeS005G031082F03LogUp_exact q11EdgeS005G031082F03LogY_exact q11EdgeS005G031082F03LogH0_exact q11EdgeS005G031082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F03LogDown = N3.frac (837223123989) (1099511627776) := by simp only [q11EdgeS005G031082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082F03LogUp = N3.frac (418611561995) (549755813888) := by simp only [q11EdgeS005G031082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082F03LogY = N3.frac (-262288503787) (1936734751765) := by simp only [q11EdgeS005G031082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082F03LogH0 = N3.frac (517739301039348548274652924672716121692666461329963339706283615237043500231090772479235434986356289481718374817069690960470812) (514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125) := by simp only [q11EdgeS005G031082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082F03LogP6 = N3.frac (106011033490209540379764287295788375550747470358547707945438186004704962139154434178042267273285794028462792585465561289607900015873995281) (2785106100417214187895537034820439481849045270559002941037705796669909342003203742650057499184060768442190300783318458576583537837738467734619140625) := by simp only [q11EdgeS005G031082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (837223123989 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1936734751765 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-262288503787 : Int) * 1 < (0 : Int) * 1936734751765 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G031082F03LogY) = N3.frac (262288503787) (1936734751765) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-262288503787) (1936734751765))
  have hInt18 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-262288503787 : Int) * (517739301039348548274652924672716121692666461329963339706283615237043500231090772479235434986356289481718374817069690960470812 : Int) * (996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625 : Int) = (-135797066621337904740149255949130328220162899992671978483122737482797335013046187452560698768283503927056958220474469069728368240564965044 : Int) * 1936734751765 * 514558419069191349408560568903916948910150743141237871475023436153683936649450199603940265940831558750042488763878905830078125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogH0) = N3.frac (-135797066621337904740149255949130328220162899992671978483122737482797335013046187452560698768283503927056958220474469069728368240564965044) (996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-135797066621337904740149255949130328220162899992671978483122737482797335013046187452560698768283503927056958220474469069728368240564965044 : Int) * (996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625 : Int) = (-271594133242675809480298511898260656440325799985343956966245474965594670026092374905121397536567007854113916440948938139456736481129930088 : Int) * 1 * 996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogH0)) = N3.frac (-271594133242675809480298511898260656440325799985343956966245474965594670026092374905121397536567007854113916440948938139456736481129930088) (996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2785106100417214187895537034820439481849045270559002941037705796669909342003203742650057499184060768442190300783318458576583537837738467734619140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5394011772030720483126698986884328021227115915278337823796566067618598433129629288356078053945218622413560577940470959924261953395957896156999063215177001953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (262288503787 : Int) * (106011033490209540379764287295788375550747470358547707945438186004704962139154434178042267273285794028462792585465561289607900015873995281 : Int) * (5394011772030720483126698986884328021227115915278337823796566067618598433129629288356078053945218622413560577940470959924261953395957896156999063215177001953125 : Int) = (27805475359060608859321334686548745329792806089818610743267233639269467861853299429885281451955287150967765158841479393467402287058683771375388629147 : Int) * 1936734751765 * 2785106100417214187895537034820439481849045270559002941037705796669909342003203742650057499184060768442190300783318458576583537837738467734619140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G031082F03LogY) * q11EdgeS005G031082F03LogP6) = N3.frac (27805475359060608859321334686548745329792806089818610743267233639269467861853299429885281451955287150967765158841479393467402287058683771375388629147) (5394011772030720483126698986884328021227115915278337823796566067618598433129629288356078053945218622413560577940470959924261953395957896156999063215177001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1936734751765 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-262288503787 : Int) * (-262288503787 : Int) * (3750941498694236170615225 : Int) = (68795259218823113341369 : Int) * 1936734751765 * 1936734751765 := by decide +kernel
  have hBridge37 : (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) = N3.frac (68795259218823113341369) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G031082F03LogY ^ 2) = (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogY) := pow_two q11EdgeS005G031082F03LogY
  have hBridge39 : (q11EdgeS005G031082F03LogY ^ 2) = N3.frac (68795259218823113341369) (3750941498694236170615225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3750941498694236170615225 - (68795259218823113341369 : Int) * 1) * (3750941498694236170615225 : Int) = (3682146239475413057273856 : Int) * 1 * 3750941498694236170615225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G031082F03LogY ^ 2)) = N3.frac (3682146239475413057273856) (3750941498694236170615225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5394011772030720483126698986884328021227115915278337823796566067618598433129629288356078053945218622413560577940470959924261953395957896156999063215177001953125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3750941498694236170615225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5295081293318797980023194901436761303736976825551843332796101016257605688603290319137539091673401797289665099895965040821577379285519984048910788198400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3682146239475413057273856 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (27805475359060608859321334686548745329792806089818610743267233639269467861853299429885281451955287150967765158841479393467402287058683771375388629147 : Int) * 3750941498694236170615225 * (5295081293318797980023194901436761303736976825551843332796101016257605688603290319137539091673401797289665099895965040821577379285519984048910788198400000000000 : Int) = (27805475359060608859321334686548745329792806089818610743267233639269467861853299429885281451955287150967765158841479393467402287058683771375388629147 : Int) * 5394011772030720483126698986884328021227115915278337823796566067618598433129629288356078053945218622413560577940470959924261953395957896156999063215177001953125 * (3682146239475413057273856 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G031082F03LogY) * q11EdgeS005G031082F03LogP6) / ((1 : Rat) - (q11EdgeS005G031082F03LogY ^ 2))) = N3.frac (27805475359060608859321334686548745329792806089818610743267233639269467861853299429885281451955287150967765158841479393467402287058683771375388629147) (5295081293318797980023194901436761303736976825551843332796101016257605688603290319137539091673401797289665099895965040821577379285519984048910788198400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5295081293318797980023194901436761303736976825551843332796101016257605688603290319137539091673401797289665099895965040821577379285519984048910788198400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2647540646659398990011597450718380651868488412775921666398050508128802844301645159568769545836700898644832549947982520410788689642759992024455394099200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (27805475359060608859321334686548745329792806089818610743267233639269467861853299429885281451955287150967765158841479393467402287058683771375388629147 : Int) * (2647540646659398990011597450718380651868488412775921666398050508128802844301645159568769545836700898644832549947982520410788689642759992024455394099200000000000 : Int) = (27805475359060608859321334686548745329792806089818610743267233639269467861853299429885281451955287150967765158841479393467402287058683771375388629147 : Int) * 1 * 5295081293318797980023194901436761303736976825551843332796101016257605688603290319137539091673401797289665099895965040821577379285519984048910788198400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G031082F03LogY) * q11EdgeS005G031082F03LogP6) / ((1 : Rat) - (q11EdgeS005G031082F03LogY ^ 2)))) = N3.frac (27805475359060608859321334686548745329792806089818610743267233639269467861853299429885281451955287150967765158841479393467402287058683771375388629147) (2647540646659398990011597450718380651868488412775921666398050508128802844301645159568769545836700898644832549947982520410788689642759992024455394099200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G031082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G031082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G031082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G031082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((418611561995 : Int) * 1099511627776 - (837223123989 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G031082F03LogUp - q11EdgeS005G031082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (837223123989 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (837223123989 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (837223123989 : Int) = (1 : Int) * 1099511627776 * (837223123989 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082F03LogUp - q11EdgeS005G031082F03LogDown) / q11EdgeS005G031082F03LogDown) = N3.frac (1) (837223123989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2647540646659398990011597450718380651868488412775921666398050508128802844301645159568769545836700898644832549947982520410788689642759992024455394099200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (17473768267952033334076543174741312302332023524321082998227133353650098772390858053153879002522225931055894829656684634711205351642215947361405601054720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-271594133242675809480298511898260656440325799985343956966245474965594670026092374905121397536567007854113916440948938139456736481129930088 : Int) * 2647540646659398990011597450718380651868488412775921666398050508128802844301645159568769545836700898644832549947982520410788689642759992024455394099200000000000 - (27805475359060608859321334686548745329792806089818610743267233639269467861853299429885281451955287150967765158841479393467402287058683771375388629147 : Int) * 996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625) * (17473768267952033334076543174741312302332023524321082998227133353650098772390858053153879002522225931055894829656684634711205351642215947361405601054720000000000 : Int) = (-4762139602007816153544586792670386285352918734825359202296438134019461981922895263200895945048640357213845533451824391503470883519942942507533055439214122810367 : Int) * 996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625 * 2647540646659398990011597450718380651868488412775921666398050508128802844301645159568769545836700898644832549947982520410788689642759992024455394099200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082F03LogY) * q11EdgeS005G031082F03LogP6) / ((1 : Rat) - (q11EdgeS005G031082F03LogY ^ 2))))) = N3.frac (-4762139602007816153544586792670386285352918734825359202296438134019461981922895263200895945048640357213845533451824391503470883519942942507533055439214122810367) (17473768267952033334076543174741312302332023524321082998227133353650098772390858053153879002522225931055894829656684634711205351642215947361405601054720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G031082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17473768267952033334076543174741312302332023524321082998227133353650098772390858053153879002522225931055894829656684634711205351642215947361405601054720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (853211341208595377640456209704165639762305836148490380772809245783696229120647365876654248170030563039838614729330304429258073810655075554756132864000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4762139602007816153544586792670386285352918734825359202296438134019461981922895263200895945048640357213845533451824391503470883519942942507533055439214122810367 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 17473768267952033334076543174741312302332023524321082998227133353650098772390858053153879002522225931055894829656684634711205351642215947361405601054720000000000) * (853211341208595377640456209704165639762305836148490380772809245783696229120647365876654248170030563039838614729330304429258073810655075554756132864000000000000000000000 : Int) = (2133077794567741566772336831585230347356406926158674581481770428586029965523044286129431292936075920490604230971646321237784603257320335214849681068807559959693418349277 : Int) * 17473768267952033334076543174741312302332023524321082998227133353650098772390858053153879002522225931055894829656684634711205351642215947361405601054720000000000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082F03LogY) * q11EdgeS005G031082F03LogP6) / ((1 : Rat) - (q11EdgeS005G031082F03LogY ^ 2))))) + ((q11EdgeS005G031082F03LogK : Rat) * L2.lo)) = N3.frac (2133077794567741566772336831585230347356406926158674581481770428586029965523044286129431292936075920490604230971646321237784603257320335214849681068807559959693418349277) (853211341208595377640456209704165639762305836148490380772809245783696229120647365876654248170030563039838614729330304429258073810655075554756132864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2647540646659398990011597450718380651868488412775921666398050508128802844301645159568769545836700898644832549947982520410788689642759992024455394099200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (87368841339760166670382715873706561511660117621605414991135666768250493861954290265769395012611129655279474148283423173556026758211079736807028005273600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-271594133242675809480298511898260656440325799985343956966245474965594670026092374905121397536567007854113916440948938139456736481129930088 : Int) * 2647540646659398990011597450718380651868488412775921666398050508128802844301645159568769545836700898644832549947982520410788689642759992024455394099200000000000 + (27805475359060608859321334686548745329792806089818610743267233639269467861853299429885281451955287150967765158841479393467402287058683771375388629147 : Int) * 996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625) * (87368841339760166670382715873706561511660117621605414991135666768250493861954290265769395012611129655279474148283423173556026758211079736807028005273600000000000 : Int) = (-23810698008203919394024933778636723337452376482360470809554162361041672489422691437122161962870773210240178715295249457033816777630866161591792148285294964528133 : Int) * 996563172024561150456073932982094770183676986806375605345996489016662385437040918153666952272804493113441553159313814381336168692431640625 * 2647540646659398990011597450718380651868488412775921666398050508128802844301645159568769545836700898644832549947982520410788689642759992024455394099200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F03LogY) * q11EdgeS005G031082F03LogP6) / ((1 : Rat) - (q11EdgeS005G031082F03LogY ^ 2))))) = N3.frac (-23810698008203919394024933778636723337452376482360470809554162361041672489422691437122161962870773210240178715295249457033816777630866161591792148285294964528133) (87368841339760166670382715873706561511660117621605414991135666768250493861954290265769395012611129655279474148283423173556026758211079736807028005273600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (87368841339760166670382715873706561511660117621605414991135666768250493861954290265769395012611129655279474148283423173556026758211079736807028005273600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (837223123989 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (87368841339760166670382715873706561511660117621605414991135666768250493861954290265769395012611129655279474148283423173556026758211079736807028005273600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-23810698008203919394024933778636723337452376482360470809554162361041672489422691437122161962870773210240178715295249457033816777630866161591792148285294964528133 : Int) * 837223123989 + (1 : Int) * 87368841339760166670382715873706561511660117621605414991135666768250493861954290265769395012611129655279474148283423173556026758211079736807028005273600000000000) * (87368841339760166670382715873706561511660117621605414991135666768250493861954290265769395012611129655279474148283423173556026758211079736807028005273600000000000 : Int) = (-23810698008099563889695949099018627233181962639062665922480974845082735921106168449979446536481834549364288413291462151858613466439854118807708448982894964528133 : Int) * 87368841339760166670382715873706561511660117621605414991135666768250493861954290265769395012611129655279474148283423173556026758211079736807028005273600000000000 * 837223123989 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F03LogY) * q11EdgeS005G031082F03LogP6) / ((1 : Rat) - (q11EdgeS005G031082F03LogY ^ 2))))) + ((q11EdgeS005G031082F03LogUp - q11EdgeS005G031082F03LogDown) / q11EdgeS005G031082F03LogDown)) = N3.frac (-23810698008099563889695949099018627233181962639062665922480974845082735921106168449979446536481834549364288413291462151858613466439854118807708448982894964528133) (87368841339760166670382715873706561511660117621605414991135666768250493861954290265769395012611129655279474148283423173556026758211079736807028005273600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G031082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (87368841339760166670382715873706561511660117621605414991135666768250493861954290265769395012611129655279474148283423173556026758211079736807028005273600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (853211341208595377640456209704165639762305836148490380772809245783696229120647365876654248170030563039838614729330304429258073810655075554756132864000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-23810698008099563889695949099018627233181962639062665922480974845082735921106168449979446536481834549364288413291462151858613466439854118807708448982894964528133 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 87368841339760166670382715873706561511660117621605414991135666768250493861954290265769395012611129655279474148283423173556026758211079736807028005273600000000000) * (853211341208595377640456209704165639762305836148490380772809245783696229120647365876654248170030563039838614729330304429258073810655075554756132864000000000000000000000 : Int) = (2133077794586682161287731951015819652632424132199289389441222150221781876152661967116716792586556236875057520366354371279580099817408170043210823014569473714292345224483 : Int) * 87368841339760166670382715873706561511660117621605414991135666768250493861954290265769395012611129655279474148283423173556026758211079736807028005273600000000000 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F03LogY) * q11EdgeS005G031082F03LogP6) / ((1 : Rat) - (q11EdgeS005G031082F03LogY ^ 2))))) + ((q11EdgeS005G031082F03LogUp - q11EdgeS005G031082F03LogDown) / q11EdgeS005G031082F03LogDown)) + ((q11EdgeS005G031082F03LogK : Rat) * L2.hi)) = N3.frac (2133077794586682161287731951015819652632424132199289389441222150221781876152661967116716792586556236875057520366354371279580099817408170043210823014569473714292345224483) (853211341208595377640456209704165639762305836148490380772809245783696229120647365876654248170030563039838614729330304429258073810655075554756132864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (853211341208595377640456209704165639762305836148490380772809245783696229120647365876654248170030563039838614729330304429258073810655075554756132864000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2748842783495 : Int) * 853211341208595377640456209704165639762305836148490380772809245783696229120647365876654248170030563039838614729330304429258073810655075554756132864000000000000000000000 ≤ (2133077794567741566772336831585230347356406926158674581481770428586029965523044286129431292936075920490604230971646321237784603257320335214849681068807559959693418349277 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2133077794567741566772336831585230347356406926158674581481770428586029965523044286129431292936075920490604230971646321237784603257320335214849681068807559959693418349277 : Int) * 1099511627776 < ((2748842783495 : Int)+1) * 853211341208595377640456209704165639762305836148490380772809245783696229120647365876654248170030563039838614729330304429258073810655075554756132864000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082F03LogY) * q11EdgeS005G031082F03LogP6) / ((1 : Rat) - (q11EdgeS005G031082F03LogY ^ 2))))) + ((q11EdgeS005G031082F03LogK : Rat) * L2.lo))) = N3.frac (2748842783495) 1099511627776 := root129_rdn_cert (2748842783495 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (853211341208595377640456209704165639762305836148490380772809245783696229120647365876654248170030563039838614729330304429258073810655075554756132864000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2748842783521 : Int)-1) * 853211341208595377640456209704165639762305836148490380772809245783696229120647365876654248170030563039838614729330304429258073810655075554756132864000000000000000000000 < (2133077794586682161287731951015819652632424132199289389441222150221781876152661967116716792586556236875057520366354371279580099817408170043210823014569473714292345224483 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2133077794586682161287731951015819652632424132199289389441222150221781876152661967116716792586556236875057520366354371279580099817408170043210823014569473714292345224483 : Int) * 1099511627776 ≤ (2748842783521 : Int) * 853211341208595377640456209704165639762305836148490380772809245783696229120647365876654248170030563039838614729330304429258073810655075554756132864000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F03LogY) * q11EdgeS005G031082F03LogP6) / ((1 : Rat) - (q11EdgeS005G031082F03LogY ^ 2))))) + ((q11EdgeS005G031082F03LogUp - q11EdgeS005G031082F03LogDown) / q11EdgeS005G031082F03LogDown)) + ((q11EdgeS005G031082F03LogK : Rat) * L2.hi))) = N3.frac (2748842783521) 1099511627776 := root129_rup_cert (2748842783521 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G031082F03LogPositive.lo = N3.frac (2748842783495) (1099511627776) := by simp only [q11EdgeS005G031082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G031082F03LogPositive.hi = N3.frac (2748842783521) (1099511627776) := by simp only [q11EdgeS005G031082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2748842783495 : Int) * 1099511627776 = (2748842783495 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082F03LogY) * q11EdgeS005G031082F03LogP6) / ((1 : Rat) - (q11EdgeS005G031082F03LogY ^ 2))))) + ((q11EdgeS005G031082F03LogK : Rat) * L2.lo))) = q11EdgeS005G031082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2748842783521 : Int) * 1099511627776 = (2748842783521 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G031082F03LogY * q11EdgeS005G031082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F03LogY) * q11EdgeS005G031082F03LogP6) / ((1 : Rat) - (q11EdgeS005G031082F03LogY ^ 2))))) + ((q11EdgeS005G031082F03LogUp - q11EdgeS005G031082F03LogDown) / q11EdgeS005G031082F03LogDown)) + ((q11EdgeS005G031082F03LogK : Rat) * L2.hi))) = q11EdgeS005G031082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G031082F03LogValue : QI := ⟨((2748842783495 : Rat) / 1099511627776), ((2748842783521 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G031082F03LogValue_exact : logI q11EdgeS005G031082F03LogArgument = q11EdgeS005G031082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082F03LogArgument q11EdgeS005G031082F03LogK q11EdgeS005G031082F03LogPositive q11EdgeS005G031082F03LogValue q11EdgeS005G031082F03LogK_exact q11EdgeS005G031082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F03LogArgument = N3.frac (2525838806899237588420417434862515565201321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 207321460858047141582429878684808025000000 < (2525838806899237588420417434862515565201321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082F03LogPositive.lo = N3.frac (2748842783495) (1099511627776) := by simp only [q11EdgeS005G031082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082F03LogPositive.hi = N3.frac (2748842783521) (1099511627776) := by simp only [q11EdgeS005G031082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082F03LogValue.lo = N3.frac (2748842783495) (1099511627776) := by simp only [q11EdgeS005G031082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082F03LogValue.hi = N3.frac (2748842783521) (1099511627776) := by simp only [q11EdgeS005G031082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2748842783495 : Int) * 1099511627776 = (2748842783495 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082F03LogPositive.lo = q11EdgeS005G031082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2748842783521 : Int) * 1099511627776 = (2748842783521 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082F03LogPositive.hi = q11EdgeS005G031082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082F03AtanMagnitude : Rat := ((1575183505080842430861 : Rat) / 211271702365625000000)
def q11EdgeS005G031082F03AtanReduced : Rat := ((211271702365625000000 : Rat) / 1575183505080842430861)
def q11EdgeS005G031082F03AtanRatio : Rat := ((-730096695618342430861 : Rat) / 6512005722688994723444)
def q11EdgeS005G031082F03AtanDown : Rat := ((-61636141031 : Rat) / 549755813888)
def q11EdgeS005G031082F03AtanUp : Rat := ((-123272282061 : Rat) / 1099511627776)
def q11EdgeS005G031082F03AtanIndex : Nat := 1
theorem q11EdgeS005G031082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082F03AtanArgument = q11EdgeS005G031082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082F03AtanArgument = N3.frac (1575183505080842430861) (211271702365625000000) := by simp only [q11EdgeS005G031082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 211271702365625000000 ≤ (1575183505080842430861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G031082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G031082F03AtanMagnitude = N3.frac (1575183505080842430861) (211271702365625000000) := by simp only [q11EdgeS005G031082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1575183505080842430861 : Int) * 211271702365625000000 = (1575183505080842430861 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082F03AtanArgument = q11EdgeS005G031082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G031082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082F03AtanMagnitude = q11EdgeS005G031082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G031082F03AtanMagnitude = N3.frac (1575183505080842430861) (211271702365625000000) := by simp only [q11EdgeS005G031082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 211271702365625000000 < (1575183505080842430861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G031082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1575183505080842430861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1575183505080842430861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 211271702365625000000 * (1575183505080842430861 : Int) = (211271702365625000000 : Int) * 1 * (1575183505080842430861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G031082F03AtanMagnitude) = N3.frac (211271702365625000000) (1575183505080842430861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G031082F03AtanReduced = N3.frac (211271702365625000000) (1575183505080842430861) := by simp only [q11EdgeS005G031082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1575183505080842430861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1575183505080842430861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (211271702365625000000 : Int) * 1575183505080842430861 = (211271702365625000000 : Int) * 1575183505080842430861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G031082F03AtanMagnitude) = q11EdgeS005G031082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G031082F03AtanIndex_exact : atIdx q11EdgeS005G031082F03AtanReduced = q11EdgeS005G031082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G031082F03AtanReduced = N3.frac (211271702365625000000) (1575183505080842430861) := by simp only [q11EdgeS005G031082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1575183505080842430861 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1575183505080842430861 ≤ (211271702365625000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1575183505080842430861 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (211271702365625000000 : Int) * 8 < (3 : Int) * 1575183505080842430861 := by decide +kernel
  have hBridge25 : q11EdgeS005G031082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G031082F03AtanIndex]
theorem q11EdgeS005G031082F03AtanRatio_exact : (q11EdgeS005G031082F03AtanReduced - (q11EdgeS005G031082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082F03AtanReduced * ((q11EdgeS005G031082F03AtanIndex : Rat) / 4)) = q11EdgeS005G031082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G031082F03AtanReduced = N3.frac (211271702365625000000) (1575183505080842430861) := by simp only [q11EdgeS005G031082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G031082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G031082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G031082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1575183505080842430861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6300734020323369723444 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((211271702365625000000 : Int) * 4 - (1 : Int) * 1575183505080842430861) * (6300734020323369723444 : Int) = (-730096695618342430861 : Int) * 1575183505080842430861 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082F03AtanReduced - ((q11EdgeS005G031082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-730096695618342430861) (6300734020323369723444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1575183505080842430861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1575183505080842430861 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (211271702365625000000 : Int) * (1 : Int) * (1575183505080842430861 : Int) = (52817925591406250000 : Int) * 1575183505080842430861 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082F03AtanReduced * ((q11EdgeS005G031082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (52817925591406250000) (1575183505080842430861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1575183505080842430861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1575183505080842430861 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1575183505080842430861 + (52817925591406250000 : Int) * 1) * (1575183505080842430861 : Int) = (1628001430672248680861 : Int) * 1 * 1575183505080842430861 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082F03AtanReduced * ((q11EdgeS005G031082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1628001430672248680861) (1575183505080842430861) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6300734020323369723444 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1575183505080842430861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6512005722688994723444 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1628001430672248680861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-730096695618342430861 : Int) * 1575183505080842430861 * (6512005722688994723444 : Int) = (-730096695618342430861 : Int) * 6300734020323369723444 * (1628001430672248680861 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082F03AtanReduced - ((q11EdgeS005G031082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082F03AtanReduced * ((q11EdgeS005G031082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-730096695618342430861) (6512005722688994723444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082F03AtanRatio = N3.frac (-730096695618342430861) (6512005722688994723444) := by simp only [q11EdgeS005G031082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6512005722688994723444 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6512005722688994723444 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-730096695618342430861 : Int) * 6512005722688994723444 = (-730096695618342430861 : Int) * 6512005722688994723444 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082F03AtanReduced - ((q11EdgeS005G031082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082F03AtanReduced * ((q11EdgeS005G031082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082F03AtanDown_exact : rdn q11EdgeS005G031082F03AtanRatio = q11EdgeS005G031082F03AtanDown := by
  have hBridge1 : q11EdgeS005G031082F03AtanRatio = N3.frac (-730096695618342430861) (6512005722688994723444) := by simp only [q11EdgeS005G031082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6512005722688994723444 : Nat) := by decide +kernel
  have hInt3 : (-123272282062 : Int) * 6512005722688994723444 ≤ (-730096695618342430861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-730096695618342430861 : Int) * 1099511627776 < ((-123272282062 : Int)+1) * 6512005722688994723444 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082F03AtanRatio) = N3.frac (-123272282062) 1099511627776 := root129_rdn_cert (-123272282062 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-123272282062 : Int) * 549755813888 = (-61636141031 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082F03AtanRatio) = q11EdgeS005G031082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082F03AtanUp_exact : rup q11EdgeS005G031082F03AtanRatio = q11EdgeS005G031082F03AtanUp := by
  have hBridge1 : q11EdgeS005G031082F03AtanRatio = N3.frac (-730096695618342430861) (6512005722688994723444) := by simp only [q11EdgeS005G031082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6512005722688994723444 : Nat) := by decide +kernel
  have hInt3 : ((-123272282061 : Int)-1) * 6512005722688994723444 < (-730096695618342430861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-730096695618342430861 : Int) * 1099511627776 ≤ (-123272282061 : Int) * 6512005722688994723444 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082F03AtanRatio) = N3.frac (-123272282061) 1099511627776 := root129_rup_cert (-123272282061 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082F03AtanUp = N3.frac (-123272282061) (1099511627776) := by simp only [q11EdgeS005G031082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-123272282061 : Int) * 1099511627776 = (-123272282061 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082F03AtanRatio) = q11EdgeS005G031082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082F03AtanH0 : Rat := ((8701451563226466305157892702534405477872843262070215395117098682344072607989901359607118714980397136648861251084117914037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G031082F03AtanH1 : Rat := ((9564937644965739608012022076970916578095464362431718349049354942820274833936914892847489567326843 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G031082F03AtanH2 : Rat := ((18961529757013344224685020278816613552188801248603131325653615269573381717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G031082F03AtanH3 : Rat := ((8955540653969097221216811506991938946097228481119 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G031082F03AtanH4 : Rat := ((3290354879009490334755335 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G031082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082F03AtanP1 : Rat := ((3799013881193321742961 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G031082F03AtanP2 : Rat := ((14432506469499546131053279379583478953047521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G031082F03AtanP3 : Rat := ((54829292418041196181050814357062348637314838401042207242380249681 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G031082F03AtanP4 : Rat := ((208297242992146253497230299196056033207636241491145137983278833841388349215653284245441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G031082F03AtanP5 : Rat := ((791324117541461977087335358259910713836208106020248451604075919379675199613818996022117600141113615838090801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G031082F03AtanP6 : Rat := ((3006251307063069801638681638926141525262302662426696984439592241723584405630591532816917628363065085532402945306757369423900601761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G031082F03AtanH6_exact : hsum (-q11EdgeS005G031082F03AtanDown ^ 2) 6 0 = q11EdgeS005G031082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge8 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (-3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082F03AtanH5_exact : hsum (-q11EdgeS005G031082F03AtanDown ^ 2) 5 1 = q11EdgeS005G031082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge8 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (-3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3799013881193321742961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH6)) = q11EdgeS005G031082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F03AtanDown ^ 2) 5 0 q11EdgeS005G031082F03AtanH6 q11EdgeS005G031082F03AtanH5 q11EdgeS005G031082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ca0a4f397879741 : q11EdgeS005G031082F03AtanH4 = N3.frac (3290354879009490334755335) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanH4_exact : hsum (-q11EdgeS005G031082F03AtanDown ^ 2) 4 2 = q11EdgeS005G031082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge8 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (-3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F03AtanH4 = N3.frac (3290354879009490334755335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3ca0a4f397879741
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3799013881193321742961 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3799013881193321742961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH5) = N3.frac (-3799013881193321742961) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3799013881193321742961 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3290354879009490334755335 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH5)) = N3.frac (3290354879009490334755335) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3290354879009490334755335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3290354879009490334755335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH5)) = q11EdgeS005G031082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F03AtanDown ^ 2) 4 1 q11EdgeS005G031082F03AtanH5 q11EdgeS005G031082F03AtanH4 q11EdgeS005G031082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7cdb84d2de5c2006 : q11EdgeS005G031082F03AtanH3 = N3.frac (8955540653969097221216811506991938946097228481119) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanH3_exact : hsum (-q11EdgeS005G031082F03AtanDown ^ 2) 3 3 = q11EdgeS005G031082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge8 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (-3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F03AtanH3 = N3.frac (8955540653969097221216811506991938946097228481119) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7cdb84d2de5c2006
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F03AtanH4 = N3.frac (3290354879009490334755335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3ca0a4f397879741
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3799013881193321742961 : Int) * (3290354879009490334755335 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-12500103859409226452641199348580319717693446935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH4) = N3.frac (-12500103859409226452641199348580319717693446935) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-12500103859409226452641199348580319717693446935 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8955540653969097221216811506991938946097228481119 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH4)) = N3.frac (8955540653969097221216811506991938946097228481119) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8955540653969097221216811506991938946097228481119 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8955540653969097221216811506991938946097228481119 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH4)) = q11EdgeS005G031082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F03AtanDown ^ 2) 3 2 q11EdgeS005G031082F03AtanH4 q11EdgeS005G031082F03AtanH3 q11EdgeS005G031082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_34c0c4d2735e9113 : q11EdgeS005G031082F03AtanH2 = N3.frac (18961529757013344224685020278816613552188801248603131325653615269573381717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanH2_exact : hsum (-q11EdgeS005G031082F03AtanDown ^ 2) 2 4 = q11EdgeS005G031082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge8 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (-3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F03AtanH2 = N3.frac (18961529757013344224685020278816613552188801248603131325653615269573381717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_34c0c4d2735e9113
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F03AtanH3 = N3.frac (8955540653969097221216811506991938946097228481119) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7cdb84d2de5c2006
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3799013881193321742961 : Int) * (8955540653969097221216811506991938946097228481119 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-34022223258019718816824594283060200401134564450636041051380375759653359 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH3) = N3.frac (-34022223258019718816824594283060200401134564450636041051380375759653359) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-34022223258019718816824594283060200401134564450636041051380375759653359 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18961529757013344224685020278816613552188801248603131325653615269573381717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH3)) = N3.frac (18961529757013344224685020278816613552188801248603131325653615269573381717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18961529757013344224685020278816613552188801248603131325653615269573381717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18961529757013344224685020278816613552188801248603131325653615269573381717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH3)) = q11EdgeS005G031082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F03AtanDown ^ 2) 2 3 q11EdgeS005G031082F03AtanH3 q11EdgeS005G031082F03AtanH2 q11EdgeS005G031082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0a50f6ad4caf8763 : q11EdgeS005G031082F03AtanH1 = N3.frac (9564937644965739608012022076970916578095464362431718349049354942820274833936914892847489567326843) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanH1_exact : hsum (-q11EdgeS005G031082F03AtanDown ^ 2) 1 5 = q11EdgeS005G031082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge8 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (-3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F03AtanH1 = N3.frac (9564937644965739608012022076970916578095464362431718349049354942820274833936914892847489567326843) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0a50f6ad4caf8763
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F03AtanH2 = N3.frac (18961529757013344224685020278816613552188801248603131325653615269573381717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_34c0c4d2735e9113
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3799013881193321742961 : Int) * (18961529757013344224685020278816613552188801248603131325653615269573381717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-72035114755553927793642261411242376459706431794586140360149186221380569487459463701421410844037 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH2) = N3.frac (-72035114755553927793642261411242376459706431794586140360149186221380569487459463701421410844037) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-72035114755553927793642261411242376459706431794586140360149186221380569487459463701421410844037 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9564937644965739608012022076970916578095464362431718349049354942820274833936914892847489567326843 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH2)) = N3.frac (9564937644965739608012022076970916578095464362431718349049354942820274833936914892847489567326843) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9564937644965739608012022076970916578095464362431718349049354942820274833936914892847489567326843 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9564937644965739608012022076970916578095464362431718349049354942820274833936914892847489567326843 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH2)) = q11EdgeS005G031082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F03AtanDown ^ 2) 1 4 q11EdgeS005G031082F03AtanH2 q11EdgeS005G031082F03AtanH1 q11EdgeS005G031082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_46227e2f9654d115 : q11EdgeS005G031082F03AtanH0 = N3.frac (8701451563226466305157892702534405477872843262070215395117098682344072607989901359607118714980397136648861251084117914037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanH0_exact : hsum (-q11EdgeS005G031082F03AtanDown ^ 2) 0 6 = q11EdgeS005G031082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge8 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (-3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F03AtanH0 = N3.frac (8701451563226466305157892702534405477872843262070215395117098682344072607989901359607118714980397136648861251084117914037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_46227e2f9654d115
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F03AtanH1 = N3.frac (9564937644965739608012022076970916578095464362431718349049354942820274833936914892847489567326843) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0a50f6ad4caf8763
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3799013881193321742961 : Int) * (9564937644965739608012022076970916578095464362431718349049354942820274833936914892847489567326843 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-36337330885973404957107230073442319541639718548202057967114862981458652057320065580108969702881755856416572046321602123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH1) = N3.frac (-36337330885973404957107230073442319541639718548202057967114862981458652057320065580108969702881755856416572046321602123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-36337330885973404957107230073442319541639718548202057967114862981458652057320065580108969702881755856416572046321602123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8701451563226466305157892702534405477872843262070215395117098682344072607989901359607118714980397136648861251084117914037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH1)) = N3.frac (8701451563226466305157892702534405477872843262070215395117098682344072607989901359607118714980397136648861251084117914037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8701451563226466305157892702534405477872843262070215395117098682344072607989901359607118714980397136648861251084117914037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8701451563226466305157892702534405477872843262070215395117098682344072607989901359607118714980397136648861251084117914037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082F03AtanDown ^ 2)) * q11EdgeS005G031082F03AtanH1)) = q11EdgeS005G031082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F03AtanDown ^ 2) 0 5 q11EdgeS005G031082F03AtanH1 q11EdgeS005G031082F03AtanH0 q11EdgeS005G031082F03AtanH1_exact hBridge33
theorem q11EdgeS005G031082F03AtanP0_exact : (q11EdgeS005G031082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G031082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_65f1cfe216fcb875 : q11EdgeS005G031082F03AtanP1 = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanP1_exact : (q11EdgeS005G031082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G031082F03AtanP1 = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_65f1cfe216fcb875
  have hBridge2 : q11EdgeS005G031082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge10 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3799013881193321742961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F03AtanP0 * (q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3799013881193321742961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3799013881193321742961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F03AtanP0 * (q11EdgeS005G031082F03AtanDown ^ 2)) = q11EdgeS005G031082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F03AtanDown ^ 2) 0 q11EdgeS005G031082F03AtanP0 q11EdgeS005G031082F03AtanP1 q11EdgeS005G031082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_23a5ed6f853a2ae2 : q11EdgeS005G031082F03AtanP2 = N3.frac (14432506469499546131053279379583478953047521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanP2_exact : (q11EdgeS005G031082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G031082F03AtanP2 = N3.frac (14432506469499546131053279379583478953047521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_23a5ed6f853a2ae2
  have hBridge2 : q11EdgeS005G031082F03AtanP1 = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_65f1cfe216fcb875
  have hBridge3 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge10 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3799013881193321742961 : Int) * (3799013881193321742961 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14432506469499546131053279379583478953047521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F03AtanP1 * (q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (14432506469499546131053279379583478953047521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14432506469499546131053279379583478953047521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14432506469499546131053279379583478953047521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F03AtanP1 * (q11EdgeS005G031082F03AtanDown ^ 2)) = q11EdgeS005G031082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F03AtanDown ^ 2) 1 q11EdgeS005G031082F03AtanP1 q11EdgeS005G031082F03AtanP2 q11EdgeS005G031082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5f36bebfe6c0d194 : q11EdgeS005G031082F03AtanP3 = N3.frac (54829292418041196181050814357062348637314838401042207242380249681) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanP3_exact : (q11EdgeS005G031082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G031082F03AtanP3 = N3.frac (54829292418041196181050814357062348637314838401042207242380249681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f36bebfe6c0d194
  have hBridge2 : q11EdgeS005G031082F03AtanP2 = N3.frac (14432506469499546131053279379583478953047521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_23a5ed6f853a2ae2
  have hBridge3 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge10 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14432506469499546131053279379583478953047521 : Int) * (3799013881193321742961 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (54829292418041196181050814357062348637314838401042207242380249681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F03AtanP2 * (q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (54829292418041196181050814357062348637314838401042207242380249681) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54829292418041196181050814357062348637314838401042207242380249681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (54829292418041196181050814357062348637314838401042207242380249681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F03AtanP2 * (q11EdgeS005G031082F03AtanDown ^ 2)) = q11EdgeS005G031082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F03AtanDown ^ 2) 2 q11EdgeS005G031082F03AtanP2 q11EdgeS005G031082F03AtanP3 q11EdgeS005G031082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f3f755f2069fd4fe : q11EdgeS005G031082F03AtanP4 = N3.frac (208297242992146253497230299196056033207636241491145137983278833841388349215653284245441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanP4_exact : (q11EdgeS005G031082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G031082F03AtanP4 = N3.frac (208297242992146253497230299196056033207636241491145137983278833841388349215653284245441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f3f755f2069fd4fe
  have hBridge2 : q11EdgeS005G031082F03AtanP3 = N3.frac (54829292418041196181050814357062348637314838401042207242380249681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f36bebfe6c0d194
  have hBridge3 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge10 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54829292418041196181050814357062348637314838401042207242380249681 : Int) * (3799013881193321742961 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (208297242992146253497230299196056033207636241491145137983278833841388349215653284245441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F03AtanP3 * (q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (208297242992146253497230299196056033207636241491145137983278833841388349215653284245441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208297242992146253497230299196056033207636241491145137983278833841388349215653284245441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (208297242992146253497230299196056033207636241491145137983278833841388349215653284245441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F03AtanP3 * (q11EdgeS005G031082F03AtanDown ^ 2)) = q11EdgeS005G031082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F03AtanDown ^ 2) 3 q11EdgeS005G031082F03AtanP3 q11EdgeS005G031082F03AtanP4 q11EdgeS005G031082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8727ab3d7e61a8d9 : q11EdgeS005G031082F03AtanP5 = N3.frac (791324117541461977087335358259910713836208106020248451604075919379675199613818996022117600141113615838090801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanP5_exact : (q11EdgeS005G031082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G031082F03AtanP5 = N3.frac (791324117541461977087335358259910713836208106020248451604075919379675199613818996022117600141113615838090801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8727ab3d7e61a8d9
  have hBridge2 : q11EdgeS005G031082F03AtanP4 = N3.frac (208297242992146253497230299196056033207636241491145137983278833841388349215653284245441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f3f755f2069fd4fe
  have hBridge3 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge10 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208297242992146253497230299196056033207636241491145137983278833841388349215653284245441 : Int) * (3799013881193321742961 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (791324117541461977087335358259910713836208106020248451604075919379675199613818996022117600141113615838090801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F03AtanP4 * (q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (791324117541461977087335358259910713836208106020248451604075919379675199613818996022117600141113615838090801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (791324117541461977087335358259910713836208106020248451604075919379675199613818996022117600141113615838090801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (791324117541461977087335358259910713836208106020248451604075919379675199613818996022117600141113615838090801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F03AtanP4 * (q11EdgeS005G031082F03AtanDown ^ 2)) = q11EdgeS005G031082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F03AtanDown ^ 2) 4 q11EdgeS005G031082F03AtanP4 q11EdgeS005G031082F03AtanP5 q11EdgeS005G031082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_783d8cd9ae6ad940 : q11EdgeS005G031082F03AtanP6 = N3.frac (3006251307063069801638681638926141525262302662426696984439592241723584405630591532816917628363065085532402945306757369423900601761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanP6_exact : (q11EdgeS005G031082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G031082F03AtanP6 = N3.frac (3006251307063069801638681638926141525262302662426696984439592241723584405630591532816917628363065085532402945306757369423900601761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_783d8cd9ae6ad940
  have hBridge2 : q11EdgeS005G031082F03AtanP5 = N3.frac (791324117541461977087335358259910713836208106020248451604075919379675199613818996022117600141113615838090801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8727ab3d7e61a8d9
  have hBridge3 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61636141031 : Int) * (-61636141031 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3799013881193321742961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F03AtanDown ^ 2) = (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanDown) := pow_two q11EdgeS005G031082F03AtanDown
  have hBridge10 : (q11EdgeS005G031082F03AtanDown ^ 2) = N3.frac (3799013881193321742961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (791324117541461977087335358259910713836208106020248451604075919379675199613818996022117600141113615838090801 : Int) * (3799013881193321742961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3006251307063069801638681638926141525262302662426696984439592241723584405630591532816917628363065085532402945306757369423900601761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F03AtanP5 * (q11EdgeS005G031082F03AtanDown ^ 2)) = N3.frac (3006251307063069801638681638926141525262302662426696984439592241723584405630591532816917628363065085532402945306757369423900601761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3006251307063069801638681638926141525262302662426696984439592241723584405630591532816917628363065085532402945306757369423900601761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3006251307063069801638681638926141525262302662426696984439592241723584405630591532816917628363065085532402945306757369423900601761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F03AtanP5 * (q11EdgeS005G031082F03AtanDown ^ 2)) = q11EdgeS005G031082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F03AtanDown ^ 2) 5 q11EdgeS005G031082F03AtanP5 q11EdgeS005G031082F03AtanP6 q11EdgeS005G031082F03AtanP5_exact hBridge19
def q11EdgeS005G031082F03AtanSeries : QI := ⟨((-2107221366961711980620629513147008021398222610518167208083143591046102580133921088715879333040222723580842208057941369963944159963243880808267272215488742399 : Rat) / (45045 * 2 ^ 507)), ((-2107221366943262469849233675846039191290582475866269229657972951022475615976267284905248715908517433339046208248743870423441908262140544503256583273350315009 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G031082F03AtanShifted : QI := ⟨((239983002133015440712629216597359874241331642573707076794539846768706503920428801208708412980362772314151152974898264675804330867990386681151643850680140425999087068533297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((239983002134774923173523134307066690724308044084390076844220546318420924872164885945309150163706823957992279087288354649899755950850759016114002127079985140898371334286799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G031082F03AtanPositive : QI := ⟨((2587333035274953705973567762649158706850085609960034551804190382230482536332022327507889818061377081252783700648777696913848927576948569036510970038278284407866877656453681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2587333035276713188443461306819600491017067390492543675133387600393722949315147258660255346923129858807557254819567466621761594523000222096486157374804435734709959744794063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G031082F03AtanValue : QI := ⟨((1580511574355 : Rat) / 1099511627776), ((1580511574357 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5471b9715a234f12 : q11EdgeS005G031082F03AtanSeries.lo = N3.frac (-2107221366961711980620629513147008021398222610518167208083143591046102580133921088715879333040222723580842208057941369963944159963243880808267272215488742399) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec2e6870349605f8 : q11EdgeS005G031082F03AtanSeries.hi = N3.frac (-2107221366943262469849233675846039191290582475866269229657972951022475615976267284905248715908517433339046208248743870423441908262140544503256583273350315009) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanSeries_exact : atser q11EdgeS005G031082F03AtanRatio = q11EdgeS005G031082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082F03AtanRatio q11EdgeS005G031082F03AtanDown q11EdgeS005G031082F03AtanUp q11EdgeS005G031082F03AtanH0 q11EdgeS005G031082F03AtanP6 q11EdgeS005G031082F03AtanSeries
    q11EdgeS005G031082F03AtanDown_exact q11EdgeS005G031082F03AtanUp_exact q11EdgeS005G031082F03AtanH0_exact q11EdgeS005G031082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F03AtanDown = N3.frac (-61636141031) (549755813888) := by simp only [q11EdgeS005G031082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082F03AtanUp = N3.frac (-123272282061) (1099511627776) := by simp only [q11EdgeS005G031082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082F03AtanH0 = N3.frac (8701451563226466305157892702534405477872843262070215395117098682344072607989901359607118714980397136648861251084117914037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_46227e2f9654d115
  have hBridge7 : q11EdgeS005G031082F03AtanP6 = N3.frac (3006251307063069801638681638926141525262302662426696984439592241723584405630591532816917628363065085532402945306757369423900601761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_783d8cd9ae6ad940
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-61636141031 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-61636141031 : Int) * (8701451563226466305157892702534405477872843262070215395117098682344072607989901359607118714980397136648861251084117914037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-536323895725441890576481357336176347163909517185917889117984883144503528932969537624523015868091250314877790797371793393818066552147 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanH0) = N3.frac (-536323895725441890576481357336176347163909517185917889117984883144503528932969537624523015868091250314877790797371793393818066552147) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G031082F03AtanDown) = N3.frac (61636141031) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-61636141031) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (61636141031 : Int) * (3006251307063069801638681638926141525262302662426696984439592241723584405630591532816917628363065085532402945306757369423900601761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (185293729536767456705598976401761878443732736169138680032421119911008290944279450204657999644495925283307265657247076779110104712266762955591 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G031082F03AtanDown) * q11EdgeS005G031082F03AtanP6) = N3.frac (185293729536767456705598976401761878443732736169138680032421119911008290944279450204657999644495925283307265657247076779110104712266762955591) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (185293729536767456705598976401761878443732736169138680032421119911008290944279450204657999644495925283307265657247076779110104712266762955591 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (185293729536767456705598976401761878443732736169138680032421119911008290944279450204657999644495925283307265657247076779110104712266762955591 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G031082F03AtanDown) * q11EdgeS005G031082F03AtanP6) / (13 : Rat)) = N3.frac (185293729536767456705598976401761878443732736169138680032421119911008290944279450204657999644495925283307265657247076779110104712266762955591) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-536323895725441890576481357336176347163909517185917889117984883144503528932969537624523015868091250314877790797371793393818066552147 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (185293729536767456705598976401761878443732736169138680032421119911008290944279450204657999644495925283307265657247076779110104712266762955591 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2107221366961711980620629513147008021398222610518167208083143591046102580133921088715879333040222723580842208057941369963944159963243880808267272215488742399 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanH0) - (((-q11EdgeS005G031082F03AtanDown) * q11EdgeS005G031082F03AtanP6) / (13 : Rat))) = N3.frac (-2107221366961711980620629513147008021398222610518167208083143591046102580133921088715879333040222723580842208057941369963944159963243880808267272215488742399) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-536323895725441890576481357336176347163909517185917889117984883144503528932969537624523015868091250314877790797371793393818066552147 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (185293729536767456705598976401761878443732736169138680032421119911008290944279450204657999644495925283307265657247076779110104712266762955591 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2107221366960427895074939714672038220491758400700552140221491459993477901772937801259635476450304443643305851295728050612939437721164647782611263548206496769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanH0) + (((-q11EdgeS005G031082F03AtanDown) * q11EdgeS005G031082F03AtanP6) / (13 : Rat))) = N3.frac (-2107221366960427895074939714672038220491758400700552140221491459993477901772937801259635476450304443643305851295728050612939437721164647782611263548206496769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-123272282061 : Int) * 549755813888 - (-61636141031 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G031082F03AtanUp - q11EdgeS005G031082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2107221366960427895074939714672038220491758400700552140221491459993477901772937801259635476450304443643305851295728050612939437721164647782611263548206496769 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2107221366943262469849233675846039191290582475866269229657972951022475615976267284905248715908517433339046208248743870423441908262140544503256583273350315009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanH0) + (((-q11EdgeS005G031082F03AtanDown) * q11EdgeS005G031082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G031082F03AtanUp - q11EdgeS005G031082F03AtanDown)) = N3.frac (-2107221366943262469849233675846039191290582475866269229657972951022475615976267284905248715908517433339046208248743870423441908262140544503256583273350315009) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G031082F03AtanSeries.lo = N3.frac (-2107221366961711980620629513147008021398222610518167208083143591046102580133921088715879333040222723580842208057941369963944159963243880808267272215488742399) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5471b9715a234f12
  have hBridge53 : q11EdgeS005G031082F03AtanSeries.hi = N3.frac (-2107221366943262469849233675846039191290582475866269229657972951022475615976267284905248715908517433339046208248743870423441908262140544503256583273350315009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec2e6870349605f8
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2107221366961711980620629513147008021398222610518167208083143591046102580133921088715879333040222723580842208057941369963944159963243880808267272215488742399 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2107221366961711980620629513147008021398222610518167208083143591046102580133921088715879333040222723580842208057941369963944159963243880808267272215488742399 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanH0) - (((-q11EdgeS005G031082F03AtanDown) * q11EdgeS005G031082F03AtanP6) / (13 : Rat))) = q11EdgeS005G031082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2107221366943262469849233675846039191290582475866269229657972951022475615976267284905248715908517433339046208248743870423441908262140544503256583273350315009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2107221366943262469849233675846039191290582475866269229657972951022475615976267284905248715908517433339046208248743870423441908262140544503256583273350315009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G031082F03AtanDown * q11EdgeS005G031082F03AtanH0) + (((-q11EdgeS005G031082F03AtanDown) * q11EdgeS005G031082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G031082F03AtanUp - q11EdgeS005G031082F03AtanDown)) = q11EdgeS005G031082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4e813e58d3b2a130 : q11EdgeS005G031082F03AtanShifted.lo = N3.frac (239983002133015440712629216597359874241331642573707076794539846768706503920428801208708412980362772314151152974898264675804330867990386681151643850680140425999087068533297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d389e0b33cf1341 : q11EdgeS005G031082F03AtanShifted.hi = N3.frac (239983002134774923173523134307066690724308044084390076844220546318420924872164885945309150163706823957992279087288354649899755950850759016114002127079985140898371334286799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanShifted_exact : atanS q11EdgeS005G031082F03AtanReduced = q11EdgeS005G031082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082F03AtanReduced q11EdgeS005G031082F03AtanRatio q11EdgeS005G031082F03AtanIndex q11EdgeS005G031082F03AtanSeries q11EdgeS005G031082F03AtanShifted
    q11EdgeS005G031082F03AtanIndex_exact q11EdgeS005G031082F03AtanRatio_exact q11EdgeS005G031082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082F03AtanSeries.lo = N3.frac (-2107221366961711980620629513147008021398222610518167208083143591046102580133921088715879333040222723580842208057941369963944159963243880808267272215488742399) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5471b9715a234f12
  have hBridge9 : q11EdgeS005G031082F03AtanSeries.hi = N3.frac (-2107221366943262469849233675846039191290582475866269229657972951022475615976267284905248715908517433339046208248743870423441908262140544503256583273350315009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec2e6870349605f8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2107221366961711980620629513147008021398222610518167208083143591046102580133921088715879333040222723580842208057941369963944159963243880808267272215488742399 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (239983002133015440712629216597359874241331642573707076794539846768706503920428801208708412980362772314151152974898264675804330867990386681151643850680140425999087068533297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G031082F03AtanSeries.lo) = N3.frac (239983002133015440712629216597359874241331642573707076794539846768706503920428801208708412980362772314151152974898264675804330867990386681151643850680140425999087068533297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2107221366943262469849233675846039191290582475866269229657972951022475615976267284905248715908517433339046208248743870423441908262140544503256583273350315009 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (239983002134774923173523134307066690724308044084390076844220546318420924872164885945309150163706823957992279087288354649899755950850759016114002127079985140898371334286799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G031082F03AtanSeries.hi) = N3.frac (239983002134774923173523134307066690724308044084390076844220546318420924872164885945309150163706823957992279087288354649899755950850759016114002127079985140898371334286799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082F03AtanShifted.lo = N3.frac (239983002133015440712629216597359874241331642573707076794539846768706503920428801208708412980362772314151152974898264675804330867990386681151643850680140425999087068533297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e813e58d3b2a130
  have hBridge21 : q11EdgeS005G031082F03AtanShifted.hi = N3.frac (239983002134774923173523134307066690724308044084390076844220546318420924872164885945309150163706823957992279087288354649899755950850759016114002127079985140898371334286799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d389e0b33cf1341
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (239983002133015440712629216597359874241331642573707076794539846768706503920428801208708412980362772314151152974898264675804330867990386681151643850680140425999087068533297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (239983002133015440712629216597359874241331642573707076794539846768706503920428801208708412980362772314151152974898264675804330867990386681151643850680140425999087068533297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G031082F03AtanSeries.lo) = q11EdgeS005G031082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (239983002134774923173523134307066690724308044084390076844220546318420924872164885945309150163706823957992279087288354649899755950850759016114002127079985140898371334286799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (239983002134774923173523134307066690724308044084390076844220546318420924872164885945309150163706823957992279087288354649899755950850759016114002127079985140898371334286799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G031082F03AtanSeries.hi) = q11EdgeS005G031082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fbddd05076be2f07 : q11EdgeS005G031082F03AtanPositive.lo = N3.frac (2587333035274953705973567762649158706850085609960034551804190382230482536332022327507889818061377081252783700648777696913848927576948569036510970038278284407866877656453681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5c1dddb8df6e60f : q11EdgeS005G031082F03AtanPositive.hi = N3.frac (2587333035276713188443461306819600491017067390492543675133387600393722949315147258660255346923129858807557254819567466621761594523000222096486157374804435734709959744794063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F03AtanPositive_exact : atanP q11EdgeS005G031082F03AtanMagnitude = q11EdgeS005G031082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082F03AtanMagnitude q11EdgeS005G031082F03AtanReduced q11EdgeS005G031082F03AtanShifted q11EdgeS005G031082F03AtanPositive
    q11EdgeS005G031082F03AtanReduced_exact q11EdgeS005G031082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F03AtanMagnitude = N3.frac (1575183505080842430861) (211271702365625000000) := by simp only [q11EdgeS005G031082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 211271702365625000000 < (1575183505080842430861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G031082F03AtanShifted.lo = N3.frac (239983002133015440712629216597359874241331642573707076794539846768706503920428801208708412980362772314151152974898264675804330867990386681151643850680140425999087068533297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e813e58d3b2a130
  have hBridge24 : q11EdgeS005G031082F03AtanShifted.hi = N3.frac (239983002134774923173523134307066690724308044084390076844220546318420924872164885945309150163706823957992279087288354649899755950850759016114002127079985140898371334286799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d389e0b33cf1341
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (239983002134774923173523134307066690724308044084390076844220546318420924872164885945309150163706823957992279087288354649899755950850759016114002127079985140898371334286799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2587333035274953705973567762649158706850085609960034551804190382230482536332022327507889818061377081252783700648777696913848927576948569036510970038278284407866877656453681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082F03AtanShifted.hi) = N3.frac (2587333035274953705973567762649158706850085609960034551804190382230482536332022327507889818061377081252783700648777696913848927576948569036510970038278284407866877656453681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (239983002133015440712629216597359874241331642573707076794539846768706503920428801208708412980362772314151152974898264675804330867990386681151643850680140425999087068533297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2587333035276713188443461306819600491017067390492543675133387600393722949315147258660255346923129858807557254819567466621761594523000222096486157374804435734709959744794063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082F03AtanShifted.lo) = N3.frac (2587333035276713188443461306819600491017067390492543675133387600393722949315147258660255346923129858807557254819567466621761594523000222096486157374804435734709959744794063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082F03AtanPositive.lo = N3.frac (2587333035274953705973567762649158706850085609960034551804190382230482536332022327507889818061377081252783700648777696913848927576948569036510970038278284407866877656453681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbddd05076be2f07
  have hBridge46 : q11EdgeS005G031082F03AtanPositive.hi = N3.frac (2587333035276713188443461306819600491017067390492543675133387600393722949315147258660255346923129858807557254819567466621761594523000222096486157374804435734709959744794063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5c1dddb8df6e60f
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2587333035274953705973567762649158706850085609960034551804190382230482536332022327507889818061377081252783700648777696913848927576948569036510970038278284407866877656453681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2587333035274953705973567762649158706850085609960034551804190382230482536332022327507889818061377081252783700648777696913848927576948569036510970038278284407866877656453681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082F03AtanShifted.hi) = q11EdgeS005G031082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2587333035276713188443461306819600491017067390492543675133387600393722949315147258660255346923129858807557254819567466621761594523000222096486157374804435734709959744794063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2587333035276713188443461306819600491017067390492543675133387600393722949315147258660255346923129858807557254819567466621761594523000222096486157374804435734709959744794063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082F03AtanShifted.lo) = q11EdgeS005G031082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082F03AtanValue_exact : atanI q11EdgeS005G031082F03AtanArgument = q11EdgeS005G031082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082F03AtanArgument q11EdgeS005G031082F03AtanMagnitude q11EdgeS005G031082F03AtanPositive q11EdgeS005G031082F03AtanValue
    q11EdgeS005G031082F03AtanMagnitude_exact q11EdgeS005G031082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F03AtanArgument = N3.frac (1575183505080842430861) (211271702365625000000) := by simp only [q11EdgeS005G031082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211271702365625000000 ≤ (1575183505080842430861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G031082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082F03AtanPositive.lo = N3.frac (2587333035274953705973567762649158706850085609960034551804190382230482536332022327507889818061377081252783700648777696913848927576948569036510970038278284407866877656453681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbddd05076be2f07
  have hBridge10 : q11EdgeS005G031082F03AtanPositive.hi = N3.frac (2587333035276713188443461306819600491017067390492543675133387600393722949315147258660255346923129858807557254819567466621761594523000222096486157374804435734709959744794063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5c1dddb8df6e60f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1580511574355 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2587333035274953705973567762649158706850085609960034551804190382230482536332022327507889818061377081252783700648777696913848927576948569036510970038278284407866877656453681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1155104048563235525635701450707119193585935710713919630499521724287279580677440018710459699732765824325748158751948918937892957420499971545984004273910951962030907857043456 rfl
  have hInt13 : (2587333035274953705973567762649158706850085609960034551804190382230482536332022327507889818061377081252783700648777696913848927576948569036510970038278284407866877656453681 : Int) * 1099511627776 < ((1580511574355 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 644821243583758011165374353658105462317368011991278775778247558865678755004305163476025911947170122437700213886307226064672854604761350842775560243465048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS005G031082F03AtanPositive.lo) = N3.frac (1580511574355) 1099511627776 := root129_rdn_cert (1580511574355 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1580511574357 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2587333035276713188443461306819600491017067390492543675133387600393722949315147258660255346923129858807557254819567466621761594523000222096486157374804435734709959744794063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1289750190932229653110827340825696243916526265265090874217211807036498315501048948260879005791137422964273389148925275037930977544168231711634986326274342237953751030693887 rfl
  have hInt17 : (2587333035276713188443461306819600491017067390492543675133387600393722949315147258660255346923129858807557254819567466621761594523000222096486157374804435734709959744794063 : Int) * 1099511627776 ≤ (1580511574357 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 510175101214763883690248463539528411986777457440107532060557476116460020180696233925606605888798523799174983489330869964634834481093090677124578191101657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS005G031082F03AtanPositive.hi) = N3.frac (1580511574357) 1099511627776 := root129_rup_cert (1580511574357 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G031082F03AtanValue.lo = N3.frac (1580511574355) (1099511627776) := by simp only [q11EdgeS005G031082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G031082F03AtanValue.hi = N3.frac (1580511574357) (1099511627776) := by simp only [q11EdgeS005G031082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1580511574355 : Int) * 1099511627776 = (1580511574355 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G031082F03AtanPositive.lo) = q11EdgeS005G031082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1580511574357 : Int) * 1099511627776 = (1580511574357 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G031082F03AtanPositive.hi) = q11EdgeS005G031082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G031082F03 : EV := ⟨⟨((842200161463 : Rat) / 549755813888), ((1684400322973 : Rat) / 1099511627776)⟩, ⟨((2748842783495 : Rat) / 2199023255552), ((2748842783521 : Rat) / 2199023255552)⟩, ⟨((1580511574355 : Rat) / 1099511627776), ((1580511574357 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G031082F03AtU_exact : edge q11EdgeS005G031082F03U q11EdgeS005G031082Y = q11EdgeS005G031082F03 := by
  refine q11Edge082_exact q11EdgeS005G031082F03U q11EdgeS005G031082Y q11EdgeS005G031082F03LogArgument q11EdgeS005G031082F03AtanArgument q11EdgeS005G031082F03LogValue q11EdgeS005G031082F03AtanValue q11EdgeS005G031082F03
    q11EdgeS005G031082F03LogArgument_exact q11EdgeS005G031082F03AtanArgument_exact q11EdgeS005G031082F03LogValue_exact q11EdgeS005G031082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F03U = N3.frac (1575183505080842430861) (455325664616049445000) := by simp only [q11EdgeS005G031082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 455325664616049445000 ≤ (1575183505080842430861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G031082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082F03LogValue.lo = N3.frac (2748842783495) (1099511627776) := by simp only [q11EdgeS005G031082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082F03LogValue.hi = N3.frac (2748842783521) (1099511627776) := by simp only [q11EdgeS005G031082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2748842783495 : Int) * (2199023255552 : Int) = (2748842783495 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.lo) = N3.frac (2748842783495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2748842783521 : Int) * (2199023255552 : Int) = (2748842783521 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.hi) = N3.frac (2748842783521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082F03AtanValue.lo = N3.frac (1580511574355) (1099511627776) := by simp only [q11EdgeS005G031082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082F03AtanValue.hi = N3.frac (1580511574357) (1099511627776) := by simp only [q11EdgeS005G031082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2748842783495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (549819527943 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.lo) - (1 : Rat)) = N3.frac (549819527943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1575183505080842430861 : Int) * (549819527943 : Int) * (1001271725340363142652902768640000 : Int) = (866066651187148927388759635048923 : Int) * 455325664616049445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.lo) - (1 : Rat))) = N3.frac (866066651187148927388759635048923) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (1580511574355 : Int) * (12515896566754539283161284608 : Int) = (8347934273063873664588671875 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082F03AtanValue.lo) = N3.frac (8347934273063873664588671875) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((866066651187148927388759635048923 : Int) * 12515896566754539283161284608 + (8347934273063873664588671875 : Int) * 1001271725340363142652902768640000) * (1001271725340363142652902768640000 : Int) = (1533901393032258820555853385048923 : Int) * 1001271725340363142652902768640000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F03AtanValue.lo)) = N3.frac (1533901393032258820555853385048923) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2748842783521 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (549819527969 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.hi) - (1 : Rat)) = N3.frac (549819527969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1575183505080842430861 : Int) * (549819527969 : Int) * (1001271725340363142652902768640000 : Int) = (866066651228103698520861538251309 : Int) * 455325664616049445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.hi) - (1 : Rat))) = N3.frac (866066651228103698520861538251309) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (1580511574357 : Int) * (12515896566754539283161284608 : Int) = (8347934273074437249706953125 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082F03AtanValue.hi) = N3.frac (8347934273074437249706953125) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((866066651228103698520861538251309 : Int) * 12515896566754539283161284608 + (8347934273074437249706953125 : Int) * 1001271725340363142652902768640000) * (1001271725340363142652902768640000 : Int) = (1533901393074058678497417788251309 : Int) * 1001271725340363142652902768640000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F03AtanValue.hi)) = N3.frac (1533901393074058678497417788251309) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1001271725340363142652902768640000 : Nat) := by decide +kernel
  have hInt79 : (1684400322926 : Int) * 1001271725340363142652902768640000 ≤ (1533901393032258820555853385048923 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1533901393032258820555853385048923 : Int) * 1099511627776 < ((1684400322926 : Int)+1) * 1001271725340363142652902768640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F03AtanValue.lo))) = N3.frac (1684400322926) 1099511627776 := root129_rdn_cert (1684400322926 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1001271725340363142652902768640000 : Nat) := by decide +kernel
  have hInt83 : ((1684400322973 : Int)-1) * 1001271725340363142652902768640000 < (1533901393074058678497417788251309 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1533901393074058678497417788251309 : Int) * 1099511627776 ≤ (1684400322973 : Int) * 1001271725340363142652902768640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F03AtanValue.hi))) = N3.frac (1684400322973) 1099511627776 := root129_rup_cert (1684400322973 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082F03.g.lo = N3.frac (842200161463) (549755813888) := by simp only [q11EdgeS005G031082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1684400322926 : Int) * 549755813888 = (842200161463 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F03AtanValue.lo))) = q11EdgeS005G031082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082F03.g.hi = N3.frac (1684400322973) (1099511627776) := by simp only [q11EdgeS005G031082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1684400322973 : Int) * 1099511627776 = (1684400322973 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F03AtanValue.hi))) = q11EdgeS005G031082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082F03.l.lo = N3.frac (2748842783495) (2199023255552) := by simp only [q11EdgeS005G031082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2748842783495 : Int) * 2199023255552 = (2748842783495 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.lo) = q11EdgeS005G031082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082F03.l.hi = N3.frac (2748842783521) (2199023255552) := by simp only [q11EdgeS005G031082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2748842783521 : Int) * 2199023255552 = (2748842783521 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F03LogValue.hi) = q11EdgeS005G031082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082F03.a.lo = N3.frac (1580511574355) (1099511627776) := by simp only [q11EdgeS005G031082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1580511574355 : Int) * 1099511627776 = (1580511574355 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082F03AtanValue.lo = q11EdgeS005G031082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082F03.a.hi = N3.frac (1580511574357) (1099511627776) := by simp only [q11EdgeS005G031082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1580511574357 : Int) * 1099511627776 = (1580511574357 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082F03AtanValue.hi = q11EdgeS005G031082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082F03_exact : edge (q11EdgeS005G031082X + frequencyEdge 3) q11EdgeS005G031082Y = q11EdgeS005G031082F03 := by
  rw [q11EdgeS005G031082F03U_exact]
  exact q11EdgeS005G031082F03AtU_exact

end Li2Lean.P0.Q11Data
end
