/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G001.Coordinates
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

def q11EdgeS005G001082P05U : Rat := ((2489489457767951422933 : Rat) / 3806096900343395022500)
def q11EdgeS005G001082P05LogArgument : Rat := ((23320814648064763385080077422746819438322489 : Rat) / 14486373614803599461343280641477775506250000)
def q11EdgeS005G001082P05AtanArgument : Rat := ((2489489457767951422933 : Rat) / 4138025723425000000000)
theorem q11EdgeS005G001082P05U_exact : q11EdgeS005G001082X - pinnedEdge 5 = q11EdgeS005G001082P05U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 32 - (28 : Int) * 7612193800686790045000) * (3806096900343395022500 : Int) = (2489489457767951422933 : Int) * 7612193800686790045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X - pinnedEdge 5) = N3.frac (2489489457767951422933) (3806096900343395022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082P05U = N3.frac (2489489457767951422933) (3806096900343395022500) := by simp only [q11EdgeS005G001082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2489489457767951422933 : Int) * 3806096900343395022500 = (2489489457767951422933 : Int) * 3806096900343395022500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X - pinnedEdge 5) = q11EdgeS005G001082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082P05LogArgument_exact : q11EdgeS005G001082P05U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082P05LogArgument := by
  have hBridge1 : q11EdgeS005G001082P05U = N3.frac (2489489457767951422933) (3806096900343395022500) := by simp only [q11EdgeS005G001082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2489489457767951422933 : Int) * (2489489457767951422933 : Int) * (14486373614803599461343280641477775506250000 : Int) = (6197557760337768791349452422746819438322489 : Int) * 3806096900343395022500 * 3806096900343395022500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P05U * q11EdgeS005G001082P05U) = N3.frac (6197557760337768791349452422746819438322489) (14486373614803599461343280641477775506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05U ^ 2) = (q11EdgeS005G001082P05U * q11EdgeS005G001082P05U) := pow_two q11EdgeS005G001082P05U
  have hBridge8 : (q11EdgeS005G001082P05U ^ 2) = N3.frac (6197557760337768791349452422746819438322489) (14486373614803599461343280641477775506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2317819778368575913814924902636444081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1655210289370000000 : Int) * (1655210289370000000 : Int) * (2317819778368575913814924902636444081 : Int) = (2739721102036319134996900000000000000 : Int) * 1522438760137358009 * 1522438760137358009 := by decide +kernel
  have hBridge14 : (q11EdgeS005G001082Y * q11EdgeS005G001082Y) = N3.frac (2739721102036319134996900000000000000) (2317819778368575913814924902636444081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G001082Y ^ 2) = (q11EdgeS005G001082Y * q11EdgeS005G001082Y) := pow_two q11EdgeS005G001082Y
  have hBridge16 : (q11EdgeS005G001082Y ^ 2) = N3.frac (2739721102036319134996900000000000000) (2317819778368575913814924902636444081) := hBridge15.trans hBridge14
  have hInt17 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2317819778368575913814924902636444081 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((6197557760337768791349452422746819438322489 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 14486373614803599461343280641477775506250000) * (14486373614803599461343280641477775506250000 : Int) = (23320814648064763385080077422746819438322489 : Int) * 14486373614803599461343280641477775506250000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082P05U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (23320814648064763385080077422746819438322489) (14486373614803599461343280641477775506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082P05LogArgument = N3.frac (23320814648064763385080077422746819438322489) (14486373614803599461343280641477775506250000) := by simp only [q11EdgeS005G001082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23320814648064763385080077422746819438322489 : Int) * 14486373614803599461343280641477775506250000 = (23320814648064763385080077422746819438322489 : Int) * 14486373614803599461343280641477775506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082P05U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082P05AtanArgument_exact : q11EdgeS005G001082P05U / q11EdgeS005G001082Y = q11EdgeS005G001082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G001082P05U = N3.frac (2489489457767951422933) (3806096900343395022500) := by simp only [q11EdgeS005G001082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2489489457767951422933 : Int) * 1522438760137358009 * (4138025723425000000000 : Int) = (2489489457767951422933 : Int) * 3806096900343395022500 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P05U / q11EdgeS005G001082Y) = N3.frac (2489489457767951422933) (4138025723425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082P05AtanArgument = N3.frac (2489489457767951422933) (4138025723425000000000) := by simp only [q11EdgeS005G001082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2489489457767951422933 : Int) * 4138025723425000000000 = (2489489457767951422933 : Int) * 4138025723425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P05U / q11EdgeS005G001082Y) = q11EdgeS005G001082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082P05LogK : Int := 1
def q11EdgeS005G001082P05LogDown : Rat := ((110627698987 : Rat) / 137438953472)
def q11EdgeS005G001082P05LogUp : Rat := ((885021591897 : Rat) / 1099511627776)
def q11EdgeS005G001082P05LogY : Rat := ((-26811254485 : Rat) / 248066652459)
theorem q11EdgeS005G001082P05LogK_exact : logRed q11EdgeS005G001082P05LogArgument = q11EdgeS005G001082P05LogK := by
  have hBridge1 : q11EdgeS005G001082P05LogArgument = N3.frac (23320814648064763385080077422746819438322489) (14486373614803599461343280641477775506250000) := by simp only [q11EdgeS005G001082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (14486373614803599461343280641477775506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4156577229792466522089506640195301982031591 : Int) * 23320814648064763385080077422746819438322489 + (6691444644731455976103484684779373504471159 : Int) * 14486373614803599461343280641477775506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082P05LogArgument.num = (23320814648064763385080077422746819438322489 : Int) ∧ q11EdgeS005G001082P05LogArgument.den = (14486373614803599461343280641477775506250000 : Nat) := N3.canonical hInt2 (-4156577229792466522089506640195301982031591) (6691444644731455976103484684779373504471159) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23320814648064763385080077422746819438322489 := by decide +kernel
  have hInt6 : (23320814648064763385080077422746819438322489 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 23320814648064763385080077422746819438322489 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 14486373614803599461343280641477775506250000 := by decide +kernel
  have hInt9 : (14486373614803599461343280641477775506250000 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 14486373614803599461343280641477775506250000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28972747229607198922686561282955551012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23320814648064763385080077422746819438322489 : Int) * 1 * (28972747229607198922686561282955551012500000 : Int) = (23320814648064763385080077422746819438322489 : Int) * 14486373614803599461343280641477775506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P05LogArgument / pow2z (1 : Int)) = N3.frac (23320814648064763385080077422746819438322489) (28972747229607198922686561282955551012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (28972747229607198922686561282955551012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (23320814648064763385080077422746819438322489 : Int) * 3 ≤ (4 : Int) * 28972747229607198922686561282955551012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G001082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (28972747229607198922686561282955551012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 28972747229607198922686561282955551012500000 ≤ (23320814648064763385080077422746819438322489 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G001082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23320814648064763385080077422746819438322489 : Int) - (Nat.log2 14486373614803599461343280641477775506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G001082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G001082P05LogDown_exact : rdn (q11EdgeS005G001082P05LogArgument / pow2z q11EdgeS005G001082P05LogK) = q11EdgeS005G001082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P05LogArgument = N3.frac (23320814648064763385080077422746819438322489) (14486373614803599461343280641477775506250000) := by simp only [q11EdgeS005G001082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28972747229607198922686561282955551012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23320814648064763385080077422746819438322489 : Int) * 1 * (28972747229607198922686561282955551012500000 : Int) = (23320814648064763385080077422746819438322489 : Int) * 14486373614803599461343280641477775506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P05LogArgument / pow2z q11EdgeS005G001082P05LogK) = N3.frac (23320814648064763385080077422746819438322489) (28972747229607198922686561282955551012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28972747229607198922686561282955551012500000 : Nat) := by decide +kernel
  have hInt17 : (885021591896 : Int) * 28972747229607198922686561282955551012500000 ≤ (23320814648064763385080077422746819438322489 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (23320814648064763385080077422746819438322489 : Int) * 1099511627776 < ((885021591896 : Int)+1) * 28972747229607198922686561282955551012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082P05LogArgument / pow2z q11EdgeS005G001082P05LogK)) = N3.frac (885021591896) 1099511627776 := root129_rdn_cert (885021591896 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P05LogDown = N3.frac (110627698987) (137438953472) := by simp only [q11EdgeS005G001082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (885021591896 : Int) * 137438953472 = (110627698987 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082P05LogArgument / pow2z q11EdgeS005G001082P05LogK)) = q11EdgeS005G001082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P05LogUp_exact : rup (q11EdgeS005G001082P05LogArgument / pow2z q11EdgeS005G001082P05LogK) = q11EdgeS005G001082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P05LogArgument = N3.frac (23320814648064763385080077422746819438322489) (14486373614803599461343280641477775506250000) := by simp only [q11EdgeS005G001082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28972747229607198922686561282955551012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23320814648064763385080077422746819438322489 : Int) * 1 * (28972747229607198922686561282955551012500000 : Int) = (23320814648064763385080077422746819438322489 : Int) * 14486373614803599461343280641477775506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P05LogArgument / pow2z q11EdgeS005G001082P05LogK) = N3.frac (23320814648064763385080077422746819438322489) (28972747229607198922686561282955551012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28972747229607198922686561282955551012500000 : Nat) := by decide +kernel
  have hInt17 : ((885021591897 : Int)-1) * 28972747229607198922686561282955551012500000 < (23320814648064763385080077422746819438322489 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (23320814648064763385080077422746819438322489 : Int) * 1099511627776 ≤ (885021591897 : Int) * 28972747229607198922686561282955551012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082P05LogArgument / pow2z q11EdgeS005G001082P05LogK)) = N3.frac (885021591897) 1099511627776 := root129_rup_cert (885021591897 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P05LogUp = N3.frac (885021591897) (1099511627776) := by simp only [q11EdgeS005G001082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (885021591897 : Int) * 1099511627776 = (885021591897 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082P05LogArgument / pow2z q11EdgeS005G001082P05LogK)) = q11EdgeS005G001082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P05LogY_exact : logCoordinate q11EdgeS005G001082P05LogDown = q11EdgeS005G001082P05LogY := by
  have hBridge1 : q11EdgeS005G001082P05LogDown = N3.frac (110627698987) (137438953472) := by simp only [q11EdgeS005G001082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((110627698987 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-26811254485 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082P05LogDown - (1 : Rat)) = N3.frac (-26811254485) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((110627698987 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (248066652459 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P05LogDown + (1 : Rat)) = N3.frac (248066652459) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-26811254485 : Int) * 137438953472 * (248066652459 : Int) = (-26811254485 : Int) * 137438953472 * (248066652459 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082P05LogDown - (1 : Rat)) / (q11EdgeS005G001082P05LogDown + (1 : Rat))) = N3.frac (-26811254485) (248066652459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082P05LogDown = ((q11EdgeS005G001082P05LogDown - (1 : Rat)) / (q11EdgeS005G001082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082P05LogDown = N3.frac (-26811254485) (248066652459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-26811254485 : Int) * 248066652459 = (-26811254485 : Int) * 248066652459 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082P05LogDown = q11EdgeS005G001082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082P05LogH0 : Rat := ((7579346547019492895403889115790380964163904388805890165081511536966716527955411818923957632523056442373246179393628 : Rat) / 7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653)
def q11EdgeS005G001082P05LogH1 : Rat := ((41184405649911493623501209019430403855128038798437245339887112275603463316719896207160421431 : Rat) / 122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813)
def q11EdgeS005G001082P05LogH2 : Rat := ((2010481923508567473548044536375593519375897492749531318578954927614048 : Rat) / 9968470698286320584708702171815828004393303739569686483622336812400865)
def q11EdgeS005G001082P05LogH3 : Rat := ((4670776589336011572914569841800327884562981519 : Rat) / 32398265501286005574730835839511432971051523733)
def q11EdgeS005G001082P05LogH4 : Rat := ((8436756728245581379636 : Rat) / 75211967187150799801499)
def q11EdgeS005G001082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P05LogP1 : Rat := ((718843367059432615225 : Rat) / 61537064062214290746681)
def q11EdgeS005G001082P05LogP2 : Rat := ((516735786365342171479441160902482901800625 : Rat) / 3786810253397065586656850942280557100512515761)
def q11EdgeS005G001082P05LogP3 : Rat := ((371452092550966217817412037934533163304236217754233005289515625 : Rat) / 233029185154745156525657972847642732570233074431499164552210470939241)
def q11EdgeS005G001082P05LogP4 : Rat := ((267015872910608544410226524500707333638624221368460792767140865492476546867250390625 : Rat) / 14339931895233148078488907361948598866599508800575576763542983499453383595483578605273409121)
def q11EdgeS005G001082P05LogP5 : Rat := ((191942589141375387716479962545326771180120570736737756427177739960933900200775411571238205994746572265625 : Rat) / 882437307684752220445088295254935977957842368337017408823006372763703667611069198427750480622710104906693485877401)
def q11EdgeS005G001082P05LogP6 : Rat := ((137976657060491572762774524209555331315735252147797964475842266750434398636550663886970867638857623292835754760225547119140625 : Rat) / 54302601133884500439689081471027016582249519375620277691401224072983462455157475244470865258662844179421734743261976803986328988713656081)
theorem q11EdgeS005G001082P05LogH6_exact : hsum (q11EdgeS005G001082P05LogY ^ 2) 6 0 = q11EdgeS005G001082P05LogH6 := by
  have hBridge1 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge8 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082P05LogH5_exact : hsum (q11EdgeS005G001082P05LogY ^ 2) 5 1 = q11EdgeS005G001082P05LogH5 := by
  have hBridge1 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge8 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (718843367059432615225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 61537064062214290746681 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH6)) = q11EdgeS005G001082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P05LogY ^ 2) 5 0 q11EdgeS005G001082P05LogH6 q11EdgeS005G001082P05LogH5 q11EdgeS005G001082P05LogH6_exact hBridge32
theorem q11EdgeS005G001082P05LogH4_exact : hsum (q11EdgeS005G001082P05LogY ^ 2) 4 2 = q11EdgeS005G001082P05LogH4 := by
  have hBridge1 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge8 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P05LogH4 = N3.frac (8436756728245581379636) (75211967187150799801499) := by simp only [q11EdgeS005G001082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (676907704684357198213491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (718843367059432615225 : Int) * (1 : Int) * (676907704684357198213491 : Int) = (718843367059432615225 : Int) * 61537064062214290746681 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH5) = N3.frac (718843367059432615225) (676907704684357198213491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (676907704684357198213491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (75211967187150799801499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 676907704684357198213491 + (718843367059432615225 : Int) * 9) * (75211967187150799801499 : Int) = (8436756728245581379636 : Int) * 9 * 676907704684357198213491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH5)) = N3.frac (8436756728245581379636) (75211967187150799801499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75211967187150799801499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (75211967187150799801499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8436756728245581379636 : Int) * 75211967187150799801499 = (8436756728245581379636 : Int) * 75211967187150799801499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH5)) = q11EdgeS005G001082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P05LogY ^ 2) 4 1 q11EdgeS005G001082P05LogH5 q11EdgeS005G001082P05LogH4 q11EdgeS005G001082P05LogH5_exact hBridge32
theorem q11EdgeS005G001082P05LogH3_exact : hsum (q11EdgeS005G001082P05LogY ^ 2) 3 3 = q11EdgeS005G001082P05LogH3 := by
  have hBridge1 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge8 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P05LogH3 = N3.frac (4670776589336011572914569841800327884562981519) (32398265501286005574730835839511432971051523733) := by simp only [q11EdgeS005G001082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P05LogH4 = N3.frac (8436756728245581379636) (75211967187150799801499) := by simp only [q11EdgeS005G001082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (75211967187150799801499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4628323643040857939247262262787347567293074819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (718843367059432615225 : Int) * (8436756728245581379636 : Int) * (4628323643040857939247262262787347567293074819 : Int) = (6064706613593376238186797001854331038558100 : Int) * 61537064062214290746681 * 75211967187150799801499 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH4) = N3.frac (6064706613593376238186797001854331038558100) (4628323643040857939247262262787347567293074819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4628323643040857939247262262787347567293074819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32398265501286005574730835839511432971051523733 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4628323643040857939247262262787347567293074819 + (6064706613593376238186797001854331038558100 : Int) * 7) * (32398265501286005574730835839511432971051523733 : Int) = (4670776589336011572914569841800327884562981519 : Int) * 7 * 4628323643040857939247262262787347567293074819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH4)) = N3.frac (4670776589336011572914569841800327884562981519) (32398265501286005574730835839511432971051523733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32398265501286005574730835839511432971051523733 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32398265501286005574730835839511432971051523733 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4670776589336011572914569841800327884562981519 : Int) * 32398265501286005574730835839511432971051523733 = (4670776589336011572914569841800327884562981519 : Int) * 32398265501286005574730835839511432971051523733 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH4)) = q11EdgeS005G001082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P05LogY ^ 2) 3 2 q11EdgeS005G001082P05LogH4 q11EdgeS005G001082P05LogH3 q11EdgeS005G001082P05LogH4_exact hBridge32
theorem q11EdgeS005G001082P05LogH2_exact : hsum (q11EdgeS005G001082P05LogY ^ 2) 2 4 = q11EdgeS005G001082P05LogH2 := by
  have hBridge1 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge8 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P05LogH2 = N3.frac (2010481923508567473548044536375593519375897492749531318578954927614048) (9968470698286320584708702171815828004393303739569686483622336812400865) := by simp only [q11EdgeS005G001082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P05LogH3 = N3.frac (4670776589336011572914569841800327884562981519) (32398265501286005574730835839511432971051523733) := by simp only [q11EdgeS005G001082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32398265501286005574730835839511432971051523733 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1993694139657264116941740434363165600878660747913937296724467362480173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (718843367059432615225 : Int) * (4670776589336011572914569841800327884562981519 : Int) * (1993694139657264116941740434363165600878660747913937296724467362480173 : Int) = (3357556770260671321260820402485583699447348967118804370897513026775 : Int) * 61537064062214290746681 * 32398265501286005574730835839511432971051523733 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH3) = N3.frac (3357556770260671321260820402485583699447348967118804370897513026775) (1993694139657264116941740434363165600878660747913937296724467362480173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1993694139657264116941740434363165600878660747913937296724467362480173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9968470698286320584708702171815828004393303739569686483622336812400865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1993694139657264116941740434363165600878660747913937296724467362480173 + (3357556770260671321260820402485583699447348967118804370897513026775 : Int) * 5) * (9968470698286320584708702171815828004393303739569686483622336812400865 : Int) = (2010481923508567473548044536375593519375897492749531318578954927614048 : Int) * 5 * 1993694139657264116941740434363165600878660747913937296724467362480173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH3)) = N3.frac (2010481923508567473548044536375593519375897492749531318578954927614048) (9968470698286320584708702171815828004393303739569686483622336812400865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9968470698286320584708702171815828004393303739569686483622336812400865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9968470698286320584708702171815828004393303739569686483622336812400865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2010481923508567473548044536375593519375897492749531318578954927614048 : Int) * 9968470698286320584708702171815828004393303739569686483622336812400865 = (2010481923508567473548044536375593519375897492749531318578954927614048 : Int) * 9968470698286320584708702171815828004393303739569686483622336812400865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH3)) = q11EdgeS005G001082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P05LogY ^ 2) 2 3 q11EdgeS005G001082P05LogH3 q11EdgeS005G001082P05LogH2 q11EdgeS005G001082P05LogH3_exact hBridge32
theorem q11EdgeS005G001082P05LogH1_exact : hsum (q11EdgeS005G001082P05LogY ^ 2) 1 5 = q11EdgeS005G001082P05LogH1 := by
  have hBridge1 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge8 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P05LogH1 = N3.frac (41184405649911493623501209019430403855128038798437245339887112275603463316719896207160421431) (122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813) := by simp only [q11EdgeS005G001082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P05LogH2 = N3.frac (2010481923508567473548044536375593519375897492749531318578954927614048) (9968470698286320584708702171815828004393303739569686483622336812400865) := by simp only [q11EdgeS005G001082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9968470698286320584708702171815828004393303739569686483622336812400865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (718843367059432615225 : Int) * (2010481923508567473548044536375593519375897492749531318578954927614048 : Int) * (122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 : Int) = (289044319061404658921732468688103383714624811610600495708974147532702692563023888417736160 : Int) * 61537064062214290746681 * 9968470698286320584708702171815828004393303739569686483622336812400865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH2) = N3.frac (289044319061404658921732468688103383714624811610600495708974147532702692563023888417736160) (122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 + (289044319061404658921732468688103383714624811610600495708974147532702692563023888417736160 : Int) * 3) * (122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 : Int) = (41184405649911493623501209019430403855128038798437245339887112275603463316719896207160421431 : Int) * 3 * 122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH2)) = N3.frac (41184405649911493623501209019430403855128038798437245339887112275603463316719896207160421431) (122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41184405649911493623501209019430403855128038798437245339887112275603463316719896207160421431 : Int) * 122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 = (41184405649911493623501209019430403855128038798437245339887112275603463316719896207160421431 : Int) * 122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH2)) = q11EdgeS005G001082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P05LogY ^ 2) 1 4 q11EdgeS005G001082P05LogH2 q11EdgeS005G001082P05LogH1 q11EdgeS005G001082P05LogH2_exact hBridge32
theorem q11EdgeS005G001082P05LogH0_exact : hsum (q11EdgeS005G001082P05LogY ^ 2) 0 6 = q11EdgeS005G001082P05LogH0 := by
  have hBridge1 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge8 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P05LogH0 = N3.frac (7579346547019492895403889115790380964163904388805890165081511536966716527955411818923957632523056442373246179393628) (7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653) := by simp only [q11EdgeS005G001082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P05LogH1 = N3.frac (41184405649911493623501209019430403855128038798437245339887112275603463316719896207160421431) (122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813) := by simp only [q11EdgeS005G001082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (718843367059432615225 : Int) * (41184405649911493623501209019430403855128038798437245339887112275603463316719896207160421431 : Int) * (7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 : Int) = (29605136827723898262578145275928708302364126366963445151345903321696260616264232375425742750981100393757466886975 : Int) * 61537064062214290746681 * 122686083992550266893738429652226901414240241960479934532534414384212281872470616956228055813 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH1) = N3.frac (29605136827723898262578145275928708302364126366963445151345903321696260616264232375425742750981100393757466886975) (7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 + (29605136827723898262578145275928708302364126366963445151345903321696260616264232375425742750981100393757466886975 : Int) * 1) * (7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 : Int) = (7579346547019492895403889115790380964163904388805890165081511536966716527955411818923957632523056442373246179393628 : Int) * 1 * 7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH1)) = N3.frac (7579346547019492895403889115790380964163904388805890165081511536966716527955411818923957632523056442373246179393628) (7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7579346547019492895403889115790380964163904388805890165081511536966716527955411818923957632523056442373246179393628 : Int) * 7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 = (7579346547019492895403889115790380964163904388805890165081511536966716527955411818923957632523056442373246179393628 : Int) * 7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P05LogY ^ 2) * q11EdgeS005G001082P05LogH1)) = q11EdgeS005G001082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P05LogY ^ 2) 0 5 q11EdgeS005G001082P05LogH1 q11EdgeS005G001082P05LogH0 q11EdgeS005G001082P05LogH1_exact hBridge32
theorem q11EdgeS005G001082P05LogP0_exact : (q11EdgeS005G001082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P05LogP0 := by
  have hBridge1 : q11EdgeS005G001082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082P05LogP1_exact : (q11EdgeS005G001082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P05LogP1 := by
  have hBridge1 : q11EdgeS005G001082P05LogP1 = N3.frac (718843367059432615225) (61537064062214290746681) := by simp only [q11EdgeS005G001082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge10 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (718843367059432615225 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 1 * 61537064062214290746681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P05LogP0 * (q11EdgeS005G001082P05LogY ^ 2)) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (718843367059432615225 : Int) * 61537064062214290746681 = (718843367059432615225 : Int) * 61537064062214290746681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P05LogP0 * (q11EdgeS005G001082P05LogY ^ 2)) = q11EdgeS005G001082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P05LogY ^ 2) 0 q11EdgeS005G001082P05LogP0 q11EdgeS005G001082P05LogP1 q11EdgeS005G001082P05LogP0_exact hBridge19
theorem q11EdgeS005G001082P05LogP2_exact : (q11EdgeS005G001082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P05LogP2 := by
  have hBridge1 : q11EdgeS005G001082P05LogP2 = N3.frac (516735786365342171479441160902482901800625) (3786810253397065586656850942280557100512515761) := by simp only [q11EdgeS005G001082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P05LogP1 = N3.frac (718843367059432615225) (61537064062214290746681) := by simp only [q11EdgeS005G001082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge10 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge9.trans hBridge8
  have hInt11 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3786810253397065586656850942280557100512515761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (718843367059432615225 : Int) * (718843367059432615225 : Int) * (3786810253397065586656850942280557100512515761 : Int) = (516735786365342171479441160902482901800625 : Int) * 61537064062214290746681 * 61537064062214290746681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P05LogP1 * (q11EdgeS005G001082P05LogY ^ 2)) = N3.frac (516735786365342171479441160902482901800625) (3786810253397065586656850942280557100512515761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3786810253397065586656850942280557100512515761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3786810253397065586656850942280557100512515761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (516735786365342171479441160902482901800625 : Int) * 3786810253397065586656850942280557100512515761 = (516735786365342171479441160902482901800625 : Int) * 3786810253397065586656850942280557100512515761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P05LogP1 * (q11EdgeS005G001082P05LogY ^ 2)) = q11EdgeS005G001082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P05LogY ^ 2) 1 q11EdgeS005G001082P05LogP1 q11EdgeS005G001082P05LogP2 q11EdgeS005G001082P05LogP1_exact hBridge19
theorem q11EdgeS005G001082P05LogP3_exact : (q11EdgeS005G001082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P05LogP3 := by
  have hBridge1 : q11EdgeS005G001082P05LogP3 = N3.frac (371452092550966217817412037934533163304236217754233005289515625) (233029185154745156525657972847642732570233074431499164552210470939241) := by simp only [q11EdgeS005G001082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P05LogP2 = N3.frac (516735786365342171479441160902482901800625) (3786810253397065586656850942280557100512515761) := by simp only [q11EdgeS005G001082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge10 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge9.trans hBridge8
  have hInt11 : (3786810253397065586656850942280557100512515761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (233029185154745156525657972847642732570233074431499164552210470939241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (516735786365342171479441160902482901800625 : Int) * (718843367059432615225 : Int) * (233029185154745156525657972847642732570233074431499164552210470939241 : Int) = (371452092550966217817412037934533163304236217754233005289515625 : Int) * 3786810253397065586656850942280557100512515761 * 61537064062214290746681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P05LogP2 * (q11EdgeS005G001082P05LogY ^ 2)) = N3.frac (371452092550966217817412037934533163304236217754233005289515625) (233029185154745156525657972847642732570233074431499164552210470939241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (233029185154745156525657972847642732570233074431499164552210470939241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (233029185154745156525657972847642732570233074431499164552210470939241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (371452092550966217817412037934533163304236217754233005289515625 : Int) * 233029185154745156525657972847642732570233074431499164552210470939241 = (371452092550966217817412037934533163304236217754233005289515625 : Int) * 233029185154745156525657972847642732570233074431499164552210470939241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P05LogP2 * (q11EdgeS005G001082P05LogY ^ 2)) = q11EdgeS005G001082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P05LogY ^ 2) 2 q11EdgeS005G001082P05LogP2 q11EdgeS005G001082P05LogP3 q11EdgeS005G001082P05LogP2_exact hBridge19
theorem q11EdgeS005G001082P05LogP4_exact : (q11EdgeS005G001082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P05LogP4 := by
  have hBridge1 : q11EdgeS005G001082P05LogP4 = N3.frac (267015872910608544410226524500707333638624221368460792767140865492476546867250390625) (14339931895233148078488907361948598866599508800575576763542983499453383595483578605273409121) := by simp only [q11EdgeS005G001082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P05LogP3 = N3.frac (371452092550966217817412037934533163304236217754233005289515625) (233029185154745156525657972847642732570233074431499164552210470939241) := by simp only [q11EdgeS005G001082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge10 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge9.trans hBridge8
  have hInt11 : (233029185154745156525657972847642732570233074431499164552210470939241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14339931895233148078488907361948598866599508800575576763542983499453383595483578605273409121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (371452092550966217817412037934533163304236217754233005289515625 : Int) * (718843367059432615225 : Int) * (14339931895233148078488907361948598866599508800575576763542983499453383595483578605273409121 : Int) = (267015872910608544410226524500707333638624221368460792767140865492476546867250390625 : Int) * 233029185154745156525657972847642732570233074431499164552210470939241 * 61537064062214290746681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P05LogP3 * (q11EdgeS005G001082P05LogY ^ 2)) = N3.frac (267015872910608544410226524500707333638624221368460792767140865492476546867250390625) (14339931895233148078488907361948598866599508800575576763542983499453383595483578605273409121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14339931895233148078488907361948598866599508800575576763542983499453383595483578605273409121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14339931895233148078488907361948598866599508800575576763542983499453383595483578605273409121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (267015872910608544410226524500707333638624221368460792767140865492476546867250390625 : Int) * 14339931895233148078488907361948598866599508800575576763542983499453383595483578605273409121 = (267015872910608544410226524500707333638624221368460792767140865492476546867250390625 : Int) * 14339931895233148078488907361948598866599508800575576763542983499453383595483578605273409121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P05LogP3 * (q11EdgeS005G001082P05LogY ^ 2)) = q11EdgeS005G001082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P05LogY ^ 2) 3 q11EdgeS005G001082P05LogP3 q11EdgeS005G001082P05LogP4 q11EdgeS005G001082P05LogP3_exact hBridge19
theorem q11EdgeS005G001082P05LogP5_exact : (q11EdgeS005G001082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P05LogP5 := by
  have hBridge1 : q11EdgeS005G001082P05LogP5 = N3.frac (191942589141375387716479962545326771180120570736737756427177739960933900200775411571238205994746572265625) (882437307684752220445088295254935977957842368337017408823006372763703667611069198427750480622710104906693485877401) := by simp only [q11EdgeS005G001082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P05LogP4 = N3.frac (267015872910608544410226524500707333638624221368460792767140865492476546867250390625) (14339931895233148078488907361948598866599508800575576763542983499453383595483578605273409121) := by simp only [q11EdgeS005G001082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge10 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge9.trans hBridge8
  have hInt11 : (14339931895233148078488907361948598866599508800575576763542983499453383595483578605273409121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (882437307684752220445088295254935977957842368337017408823006372763703667611069198427750480622710104906693485877401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (267015872910608544410226524500707333638624221368460792767140865492476546867250390625 : Int) * (718843367059432615225 : Int) * (882437307684752220445088295254935977957842368337017408823006372763703667611069198427750480622710104906693485877401 : Int) = (191942589141375387716479962545326771180120570736737756427177739960933900200775411571238205994746572265625 : Int) * 14339931895233148078488907361948598866599508800575576763542983499453383595483578605273409121 * 61537064062214290746681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P05LogP4 * (q11EdgeS005G001082P05LogY ^ 2)) = N3.frac (191942589141375387716479962545326771180120570736737756427177739960933900200775411571238205994746572265625) (882437307684752220445088295254935977957842368337017408823006372763703667611069198427750480622710104906693485877401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (882437307684752220445088295254935977957842368337017408823006372763703667611069198427750480622710104906693485877401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (882437307684752220445088295254935977957842368337017408823006372763703667611069198427750480622710104906693485877401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (191942589141375387716479962545326771180120570736737756427177739960933900200775411571238205994746572265625 : Int) * 882437307684752220445088295254935977957842368337017408823006372763703667611069198427750480622710104906693485877401 = (191942589141375387716479962545326771180120570736737756427177739960933900200775411571238205994746572265625 : Int) * 882437307684752220445088295254935977957842368337017408823006372763703667611069198427750480622710104906693485877401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P05LogP4 * (q11EdgeS005G001082P05LogY ^ 2)) = q11EdgeS005G001082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P05LogY ^ 2) 4 q11EdgeS005G001082P05LogP4 q11EdgeS005G001082P05LogP5 q11EdgeS005G001082P05LogP4_exact hBridge19
theorem q11EdgeS005G001082P05LogP6_exact : (q11EdgeS005G001082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P05LogP6 := by
  have hBridge1 : q11EdgeS005G001082P05LogP6 = N3.frac (137976657060491572762774524209555331315735252147797964475842266750434398636550663886970867638857623292835754760225547119140625) (54302601133884500439689081471027016582249519375620277691401224072983462455157475244470865258662844179421734743261976803986328988713656081) := by simp only [q11EdgeS005G001082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P05LogP5 = N3.frac (191942589141375387716479962545326771180120570736737756427177739960933900200775411571238205994746572265625) (882437307684752220445088295254935977957842368337017408823006372763703667611069198427750480622710104906693485877401) := by simp only [q11EdgeS005G001082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge10 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge9.trans hBridge8
  have hInt11 : (882437307684752220445088295254935977957842368337017408823006372763703667611069198427750480622710104906693485877401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (54302601133884500439689081471027016582249519375620277691401224072983462455157475244470865258662844179421734743261976803986328988713656081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (191942589141375387716479962545326771180120570736737756427177739960933900200775411571238205994746572265625 : Int) * (718843367059432615225 : Int) * (54302601133884500439689081471027016582249519375620277691401224072983462455157475244470865258662844179421734743261976803986328988713656081 : Int) = (137976657060491572762774524209555331315735252147797964475842266750434398636550663886970867638857623292835754760225547119140625 : Int) * 882437307684752220445088295254935977957842368337017408823006372763703667611069198427750480622710104906693485877401 * 61537064062214290746681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P05LogP5 * (q11EdgeS005G001082P05LogY ^ 2)) = N3.frac (137976657060491572762774524209555331315735252147797964475842266750434398636550663886970867638857623292835754760225547119140625) (54302601133884500439689081471027016582249519375620277691401224072983462455157475244470865258662844179421734743261976803986328988713656081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54302601133884500439689081471027016582249519375620277691401224072983462455157475244470865258662844179421734743261976803986328988713656081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (54302601133884500439689081471027016582249519375620277691401224072983462455157475244470865258662844179421734743261976803986328988713656081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137976657060491572762774524209555331315735252147797964475842266750434398636550663886970867638857623292835754760225547119140625 : Int) * 54302601133884500439689081471027016582249519375620277691401224072983462455157475244470865258662844179421734743261976803986328988713656081 = (137976657060491572762774524209555331315735252147797964475842266750434398636550663886970867638857623292835754760225547119140625 : Int) * 54302601133884500439689081471027016582249519375620277691401224072983462455157475244470865258662844179421734743261976803986328988713656081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P05LogP5 * (q11EdgeS005G001082P05LogY ^ 2)) = q11EdgeS005G001082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P05LogY ^ 2) 5 q11EdgeS005G001082P05LogP5 q11EdgeS005G001082P05LogP6 q11EdgeS005G001082P05LogP5_exact hBridge19
def q11EdgeS005G001082P05LogPositive : QI := ⟨((261759544345 : Rat) / 549755813888), ((523519088693 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082P05LogPositive_exact : logPos q11EdgeS005G001082P05LogArgument q11EdgeS005G001082P05LogK = q11EdgeS005G001082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082P05LogArgument q11EdgeS005G001082P05LogK q11EdgeS005G001082P05LogDown q11EdgeS005G001082P05LogUp q11EdgeS005G001082P05LogY q11EdgeS005G001082P05LogH0 q11EdgeS005G001082P05LogP6 q11EdgeS005G001082P05LogPositive
    q11EdgeS005G001082P05LogDown_exact q11EdgeS005G001082P05LogUp_exact q11EdgeS005G001082P05LogY_exact q11EdgeS005G001082P05LogH0_exact q11EdgeS005G001082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P05LogDown = N3.frac (110627698987) (137438953472) := by simp only [q11EdgeS005G001082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P05LogUp = N3.frac (885021591897) (1099511627776) := by simp only [q11EdgeS005G001082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P05LogY = N3.frac (-26811254485) (248066652459) := by simp only [q11EdgeS005G001082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082P05LogH0 = N3.frac (7579346547019492895403889115790380964163904388805890165081511536966716527955411818923957632523056442373246179393628) (7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653) := by simp only [q11EdgeS005G001082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P05LogP6 = N3.frac (137976657060491572762774524209555331315735252147797964475842266750434398636550663886970867638857623292835754760225547119140625) (54302601133884500439689081471027016582249519375620277691401224072983462455157475244470865258662844179421734743261976803986328988713656081) := by simp only [q11EdgeS005G001082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (110627698987 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (248066652459 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-26811254485 : Int) * 1 < (0 : Int) * 248066652459 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G001082P05LogY) = N3.frac (26811254485) (248066652459) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26811254485) (248066652459))
  have hInt18 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-26811254485 : Int) * (7579346547019492895403889115790380964163904388805890165081511536966716527955411818923957632523056442373246179393628 : Int) * (1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727 : Int) = (-203211789102145642274323157942177535945298105819483106482959066586078121805868163010146966948933778906487840671276523295421580 : Int) * 248066652459 * 7549741410191768997141310970514452255861540262438926719930165633645020267339147586548531889772075341979488712506653 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogH0) = N3.frac (-203211789102145642274323157942177535945298105819483106482959066586078121805868163010146966948933778906487840671276523295421580) (1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-203211789102145642274323157942177535945298105819483106482959066586078121805868163010146966948933778906487840671276523295421580 : Int) * (1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727 : Int) = (-406423578204291284548646315884355071890596211638966212965918133172156243611736326020293933897867557812975681342553046590843160 : Int) * 1 * 1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogH0)) = N3.frac (-406423578204291284548646315884355071890596211638966212965918133172156243611736326020293933897867557812975681342553046590843160) (1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (54302601133884500439689081471027016582249519375620277691401224072983462455157475244470865258662844179421734743261976803986328988713656081 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13470664483099025699219184063290195400308521511371782103625898304839973032118024283586050193471732906113082512147654391823796239030467456512678953179 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26811254485 : Int) * (137976657060491572762774524209555331315735252147797964475842266750434398636550663886970867638857623292835754760225547119140625 : Int) * (13470664483099025699219184063290195400308521511371782103625898304839973032118024283586050193471732906113082512147654391823796239030467456512678953179 : Int) = (3699327265438411596540642303257181456594667730220254057926796648565150646142496872069275208046662812786483098183457299809637911376953125 : Int) * 248066652459 * 54302601133884500439689081471027016582249519375620277691401224072983462455157475244470865258662844179421734743261976803986328988713656081 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G001082P05LogY) * q11EdgeS005G001082P05LogP6) = N3.frac (3699327265438411596540642303257181456594667730220254057926796648565150646142496872069275208046662812786483098183457299809637911376953125) (13470664483099025699219184063290195400308521511371782103625898304839973032118024283586050193471732906113082512147654391823796239030467456512678953179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (248066652459 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-26811254485 : Int) * (-26811254485 : Int) * (61537064062214290746681 : Int) = (718843367059432615225 : Int) * 248066652459 * 248066652459 := by decide +kernel
  have hBridge37 : (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) = N3.frac (718843367059432615225) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G001082P05LogY ^ 2) = (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogY) := pow_two q11EdgeS005G001082P05LogY
  have hBridge39 : (q11EdgeS005G001082P05LogY ^ 2) = N3.frac (718843367059432615225) (61537064062214290746681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 61537064062214290746681 - (718843367059432615225 : Int) * 1) * (61537064062214290746681 : Int) = (60818220695154858131456 : Int) * 1 * 61537064062214290746681 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G001082P05LogY ^ 2)) = N3.frac (60818220695154858131456) (61537064062214290746681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13470664483099025699219184063290195400308521511371782103625898304839973032118024283586050193471732906113082512147654391823796239030467456512678953179 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (61537064062214290746681 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (13313307320206610962568215266971699996357728027889766393344497586572034879580602577071610559446278196651816073201940208053666086145221582759504379904 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (60818220695154858131456 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3699327265438411596540642303257181456594667730220254057926796648565150646142496872069275208046662812786483098183457299809637911376953125 : Int) * 61537064062214290746681 * (13313307320206610962568215266971699996357728027889766393344497586572034879580602577071610559446278196651816073201940208053666086145221582759504379904 : Int) = (3699327265438411596540642303257181456594667730220254057926796648565150646142496872069275208046662812786483098183457299809637911376953125 : Int) * 13470664483099025699219184063290195400308521511371782103625898304839973032118024283586050193471732906113082512147654391823796239030467456512678953179 * (60818220695154858131456 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G001082P05LogY) * q11EdgeS005G001082P05LogP6) / ((1 : Rat) - (q11EdgeS005G001082P05LogY ^ 2))) = N3.frac (3699327265438411596540642303257181456594667730220254057926796648565150646142496872069275208046662812786483098183457299809637911376953125) (13313307320206610962568215266971699996357728027889766393344497586572034879580602577071610559446278196651816073201940208053666086145221582759504379904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (13313307320206610962568215266971699996357728027889766393344497586572034879580602577071610559446278196651816073201940208053666086145221582759504379904 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6656653660103305481284107633485849998178864013944883196672248793286017439790301288535805279723139098325908036600970104026833043072610791379752189952 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3699327265438411596540642303257181456594667730220254057926796648565150646142496872069275208046662812786483098183457299809637911376953125 : Int) * (6656653660103305481284107633485849998178864013944883196672248793286017439790301288535805279723139098325908036600970104026833043072610791379752189952 : Int) = (3699327265438411596540642303257181456594667730220254057926796648565150646142496872069275208046662812786483098183457299809637911376953125 : Int) * 1 * 13313307320206610962568215266971699996357728027889766393344497586572034879580602577071610559446278196651816073201940208053666086145221582759504379904 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G001082P05LogY) * q11EdgeS005G001082P05LogP6) / ((1 : Rat) - (q11EdgeS005G001082P05LogY ^ 2)))) = N3.frac (3699327265438411596540642303257181456594667730220254057926796648565150646142496872069275208046662812786483098183457299809637911376953125) (6656653660103305481284107633485849998178864013944883196672248793286017439790301288535805279723139098325908036600970104026833043072610791379752189952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G001082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G001082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G001082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((885021591897 : Int) * 137438953472 - (110627698987 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G001082P05LogUp - q11EdgeS005G001082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (885021591896 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (110627698987 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (885021591896 : Int) = (1 : Int) * 1099511627776 * (110627698987 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P05LogUp - q11EdgeS005G001082P05LogDown) / q11EdgeS005G001082P05LogDown) = N3.frac (1) (885021591896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6656653660103305481284107633485849998178864013944883196672248793286017439790301288535805279723139098325908036600970104026833043072610791379752189952 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-406423578204291284548646315884355071890596211638966212965918133172156243611736326020293933897867557812975681342553046590843160 : Int) * 6656653660103305481284107633485849998178864013944883196672248793286017439790301288535805279723139098325908036600970104026833043072610791379752189952 - (3699327265438411596540642303257181456594667730220254057926796648565150646142496872069275208046662812786483098183457299809637911376953125 : Int) * 1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727) * (512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304 : Int) = (-111230814937528875309841226818970660504937036811585640277034979298597442069058239042316044510612137616322531457458249674596894339786006391403238374945 : Int) * 1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727 * 6656653660103305481284107633485849998178864013944883196672248793286017439790301288535805279723139098325908036600970104026833043072610791379752189952 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P05LogY) * q11EdgeS005G001082P05LogP6) / ((1 : Rat) - (q11EdgeS005G001082P05LogY ^ 2))))) = N3.frac (-111230814937528875309841226818970660504937036811585640277034979298597442069058239042316044510612137616322531457458249674596894339786006391403238374945) (512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G001082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (244408765710809002904356140031056618623625053917768481323129251996528312141348456963184836644497733388469180497300480847390243681235805004234752000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-111230814937528875309841226818970660504937036811585640277034979298597442069058239042316044510612137616322531457458249674596894339786006391403238374945 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304) * (244408765710809002904356140031056618623625053917768481323129251996528312141348456963184836644497733388469180497300480847390243681235805004234752000000000000000000000 : Int) = (116372261157154522092065662425978108667994528787857456418522864768947996086508279231470973705048068864784919566520869164756482590713889730136229989875570202723556459 : Int) * 512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P05LogY) * q11EdgeS005G001082P05LogP6) / ((1 : Rat) - (q11EdgeS005G001082P05LogY ^ 2))))) + ((q11EdgeS005G001082P05LogK : Rat) * L2.lo)) = N3.frac (116372261157154522092065662425978108667994528787857456418522864768947996086508279231470973705048068864784919566520869164756482590713889730136229989875570202723556459) (244408765710809002904356140031056618623625053917768481323129251996528312141348456963184836644497733388469180497300480847390243681235805004234752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6656653660103305481284107633485849998178864013944883196672248793286017439790301288535805279723139098325908036600970104026833043072610791379752189952 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-406423578204291284548646315884355071890596211638966212965918133172156243611736326020293933897867557812975681342553046590843160 : Int) * 6656653660103305481284107633485849998178864013944883196672248793286017439790301288535805279723139098325908036600970104026833043072610791379752189952 + (3699327265438411596540642303257181456594667730220254057926796648565150646142496872069275208046662812786483098183457299809637911376953125 : Int) * 1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727) * (512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304 : Int) = (-111230814936959178910963711433103401590235430867270061446581060173676715385179205842810099992313469234283345384289131277476641915615322153051187593695 : Int) * 1872839078557362120356264553034252624191553253906872886345885226991724760034031593037643283636767910581989399551901256476309727 * 6656653660103305481284107633485849998178864013944883196672248793286017439790301288535805279723139098325908036600970104026833043072610791379752189952 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P05LogY) * q11EdgeS005G001082P05LogP6) / ((1 : Rat) - (q11EdgeS005G001082P05LogY ^ 2))))) = N3.frac (-111230814936959178910963711433103401590235430867270061446581060173676715385179205842810099992313469234283345384289131277476641915615322153051187593695) (512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (885021591896 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-111230814936959178910963711433103401590235430867270061446581060173676715385179205842810099992313469234283345384289131277476641915615322153051187593695 : Int) * 885021591896 + (1 : Int) * 512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304) * (512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304 : Int) = (-111230814936380026564262336981082326797306986440883308670703047137769816841604078252707567817496292171873699535714514708042667223129853942762506043871 : Int) * 512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304 * 885021591896 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P05LogY) * q11EdgeS005G001082P05LogP6) / ((1 : Rat) - (q11EdgeS005G001082P05LogY ^ 2))))) + ((q11EdgeS005G001082P05LogUp - q11EdgeS005G001082P05LogDown) / q11EdgeS005G001082P05LogDown)) = N3.frac (-111230814936380026564262336981082326797306986440883308670703047137769816841604078252707567817496292171873699535714514708042667223129853942762506043871) (512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G001082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (244408765710809002904356140031056618623625053917768481323129251996528312141348456963184836644497733388469180497300480847390243681235805004234752000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-111230814936380026564262336981082326797306986440883308670703047137769816841604078252707567817496292171873699535714514708042667223129853942762506043871 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304) * (244408765710809002904356140031056618623625053917768481323129251996528312141348456963184836644497733388469180497300480847390243681235805004234752000000000000000000000 : Int) = (116372261157702335863357133988228383435721868846413413285832294266619782029347865463986070386633237056535488399052996868006090647485371790878988967474996010169197461 : Int) * 512562331827954522058876287778410449859772529073756006143763157083023342863853199217257006538681710571094918818274698010066144316591030936240918626304 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P05LogY) * q11EdgeS005G001082P05LogP6) / ((1 : Rat) - (q11EdgeS005G001082P05LogY ^ 2))))) + ((q11EdgeS005G001082P05LogUp - q11EdgeS005G001082P05LogDown) / q11EdgeS005G001082P05LogDown)) + ((q11EdgeS005G001082P05LogK : Rat) * L2.hi)) = N3.frac (116372261157702335863357133988228383435721868846413413285832294266619782029347865463986070386633237056535488399052996868006090647485371790878988967474996010169197461) (244408765710809002904356140031056618623625053917768481323129251996528312141348456963184836644497733388469180497300480847390243681235805004234752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (244408765710809002904356140031056618623625053917768481323129251996528312141348456963184836644497733388469180497300480847390243681235805004234752000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (523519088690 : Int) * 244408765710809002904356140031056618623625053917768481323129251996528312141348456963184836644497733388469180497300480847390243681235805004234752000000000000000000000 ≤ (116372261157154522092065662425978108667994528787857456418522864768947996086508279231470973705048068864784919566520869164756482590713889730136229989875570202723556459 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (116372261157154522092065662425978108667994528787857456418522864768947996086508279231470973705048068864784919566520869164756482590713889730136229989875570202723556459 : Int) * 1099511627776 < ((523519088690 : Int)+1) * 244408765710809002904356140031056618623625053917768481323129251996528312141348456963184836644497733388469180497300480847390243681235805004234752000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P05LogY) * q11EdgeS005G001082P05LogP6) / ((1 : Rat) - (q11EdgeS005G001082P05LogY ^ 2))))) + ((q11EdgeS005G001082P05LogK : Rat) * L2.lo))) = N3.frac (523519088690) 1099511627776 := root129_rdn_cert (523519088690 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (244408765710809002904356140031056618623625053917768481323129251996528312141348456963184836644497733388469180497300480847390243681235805004234752000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((523519088693 : Int)-1) * 244408765710809002904356140031056618623625053917768481323129251996528312141348456963184836644497733388469180497300480847390243681235805004234752000000000000000000000 < (116372261157702335863357133988228383435721868846413413285832294266619782029347865463986070386633237056535488399052996868006090647485371790878988967474996010169197461 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (116372261157702335863357133988228383435721868846413413285832294266619782029347865463986070386633237056535488399052996868006090647485371790878988967474996010169197461 : Int) * 1099511627776 ≤ (523519088693 : Int) * 244408765710809002904356140031056618623625053917768481323129251996528312141348456963184836644497733388469180497300480847390243681235805004234752000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P05LogY) * q11EdgeS005G001082P05LogP6) / ((1 : Rat) - (q11EdgeS005G001082P05LogY ^ 2))))) + ((q11EdgeS005G001082P05LogUp - q11EdgeS005G001082P05LogDown) / q11EdgeS005G001082P05LogDown)) + ((q11EdgeS005G001082P05LogK : Rat) * L2.hi))) = N3.frac (523519088693) 1099511627776 := root129_rup_cert (523519088693 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G001082P05LogPositive.lo = N3.frac (261759544345) (549755813888) := by simp only [q11EdgeS005G001082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G001082P05LogPositive.hi = N3.frac (523519088693) (1099511627776) := by simp only [q11EdgeS005G001082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (523519088690 : Int) * 549755813888 = (261759544345 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P05LogY) * q11EdgeS005G001082P05LogP6) / ((1 : Rat) - (q11EdgeS005G001082P05LogY ^ 2))))) + ((q11EdgeS005G001082P05LogK : Rat) * L2.lo))) = q11EdgeS005G001082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (523519088693 : Int) * 1099511627776 = (523519088693 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G001082P05LogY * q11EdgeS005G001082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P05LogY) * q11EdgeS005G001082P05LogP6) / ((1 : Rat) - (q11EdgeS005G001082P05LogY ^ 2))))) + ((q11EdgeS005G001082P05LogUp - q11EdgeS005G001082P05LogDown) / q11EdgeS005G001082P05LogDown)) + ((q11EdgeS005G001082P05LogK : Rat) * L2.hi))) = q11EdgeS005G001082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G001082P05LogValue : QI := ⟨((261759544345 : Rat) / 549755813888), ((523519088693 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082P05LogValue_exact : logI q11EdgeS005G001082P05LogArgument = q11EdgeS005G001082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082P05LogArgument q11EdgeS005G001082P05LogK q11EdgeS005G001082P05LogPositive q11EdgeS005G001082P05LogValue q11EdgeS005G001082P05LogK_exact q11EdgeS005G001082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P05LogArgument = N3.frac (23320814648064763385080077422746819438322489) (14486373614803599461343280641477775506250000) := by simp only [q11EdgeS005G001082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (14486373614803599461343280641477775506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 14486373614803599461343280641477775506250000 < (23320814648064763385080077422746819438322489 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P05LogPositive.lo = N3.frac (261759544345) (549755813888) := by simp only [q11EdgeS005G001082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082P05LogPositive.hi = N3.frac (523519088693) (1099511627776) := by simp only [q11EdgeS005G001082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082P05LogValue.lo = N3.frac (261759544345) (549755813888) := by simp only [q11EdgeS005G001082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082P05LogValue.hi = N3.frac (523519088693) (1099511627776) := by simp only [q11EdgeS005G001082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (261759544345 : Int) * 549755813888 = (261759544345 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P05LogPositive.lo = q11EdgeS005G001082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (523519088693 : Int) * 1099511627776 = (523519088693 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082P05LogPositive.hi = q11EdgeS005G001082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082P05AtanMagnitude : Rat := ((2489489457767951422933 : Rat) / 4138025723425000000000)
def q11EdgeS005G001082P05AtanReduced : Rat := ((2489489457767951422933 : Rat) / 4138025723425000000000)
def q11EdgeS005G001082P05AtanRatio : Rat := ((840953192110902845866 : Rat) / 10765540904617951422933)
def q11EdgeS005G001082P05AtanDown : Rat := ((85888653559 : Rat) / 1099511627776)
def q11EdgeS005G001082P05AtanUp : Rat := ((10736081695 : Rat) / 137438953472)
def q11EdgeS005G001082P05AtanIndex : Nat := 2
theorem q11EdgeS005G001082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082P05AtanArgument = q11EdgeS005G001082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082P05AtanArgument = N3.frac (2489489457767951422933) (4138025723425000000000) := by simp only [q11EdgeS005G001082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4138025723425000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4138025723425000000000 ≤ (2489489457767951422933 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P05AtanMagnitude = N3.frac (2489489457767951422933) (4138025723425000000000) := by simp only [q11EdgeS005G001082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2489489457767951422933 : Int) * 4138025723425000000000 = (2489489457767951422933 : Int) * 4138025723425000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P05AtanArgument = q11EdgeS005G001082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082P05AtanMagnitude = q11EdgeS005G001082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G001082P05AtanMagnitude = N3.frac (2489489457767951422933) (4138025723425000000000) := by simp only [q11EdgeS005G001082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4138025723425000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2489489457767951422933 : Int) * 1 ≤ (1 : Int) * 4138025723425000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G001082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P05AtanReduced = N3.frac (2489489457767951422933) (4138025723425000000000) := by simp only [q11EdgeS005G001082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2489489457767951422933 : Int) * 4138025723425000000000 = (2489489457767951422933 : Int) * 4138025723425000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P05AtanMagnitude = q11EdgeS005G001082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P05AtanIndex_exact : atIdx q11EdgeS005G001082P05AtanReduced = q11EdgeS005G001082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G001082P05AtanReduced = N3.frac (2489489457767951422933) (4138025723425000000000) := by simp only [q11EdgeS005G001082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4138025723425000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4138025723425000000000 ≤ (2489489457767951422933 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4138025723425000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4138025723425000000000 ≤ (2489489457767951422933 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4138025723425000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (2489489457767951422933 : Int) * 8 < (5 : Int) * 4138025723425000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G001082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G001082P05AtanIndex]
theorem q11EdgeS005G001082P05AtanRatio_exact : (q11EdgeS005G001082P05AtanReduced - (q11EdgeS005G001082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082P05AtanReduced * ((q11EdgeS005G001082P05AtanIndex : Rat) / 4)) = q11EdgeS005G001082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G001082P05AtanReduced = N3.frac (2489489457767951422933) (4138025723425000000000) := by simp only [q11EdgeS005G001082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G001082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G001082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G001082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2489489457767951422933 : Int) * 2 - (1 : Int) * 4138025723425000000000) * (4138025723425000000000 : Int) = (420476596055451422933 : Int) * 4138025723425000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082P05AtanReduced - ((q11EdgeS005G001082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (420476596055451422933) (4138025723425000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2489489457767951422933 : Int) * (1 : Int) * (8276051446850000000000 : Int) = (2489489457767951422933 : Int) * 4138025723425000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P05AtanReduced * ((q11EdgeS005G001082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2489489457767951422933) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 8276051446850000000000 + (2489489457767951422933 : Int) * 1) * (8276051446850000000000 : Int) = (10765540904617951422933 : Int) * 1 * 8276051446850000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082P05AtanReduced * ((q11EdgeS005G001082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10765540904617951422933) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10765540904617951422933 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10765540904617951422933 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (420476596055451422933 : Int) * 8276051446850000000000 * (10765540904617951422933 : Int) = (840953192110902845866 : Int) * 4138025723425000000000 * (10765540904617951422933 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082P05AtanReduced - ((q11EdgeS005G001082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P05AtanReduced * ((q11EdgeS005G001082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (840953192110902845866) (10765540904617951422933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082P05AtanRatio = N3.frac (840953192110902845866) (10765540904617951422933) := by simp only [q11EdgeS005G001082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (10765540904617951422933 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (10765540904617951422933 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (840953192110902845866 : Int) * 10765540904617951422933 = (840953192110902845866 : Int) * 10765540904617951422933 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082P05AtanReduced - ((q11EdgeS005G001082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P05AtanReduced * ((q11EdgeS005G001082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082P05AtanDown_exact : rdn q11EdgeS005G001082P05AtanRatio = q11EdgeS005G001082P05AtanDown := by
  have hBridge1 : q11EdgeS005G001082P05AtanRatio = N3.frac (840953192110902845866) (10765540904617951422933) := by simp only [q11EdgeS005G001082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (10765540904617951422933 : Nat) := by decide +kernel
  have hInt3 : (85888653559 : Int) * 10765540904617951422933 ≤ (840953192110902845866 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (840953192110902845866 : Int) * 1099511627776 < ((85888653559 : Int)+1) * 10765540904617951422933 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082P05AtanRatio) = N3.frac (85888653559) 1099511627776 := root129_rdn_cert (85888653559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (85888653559 : Int) * 1099511627776 = (85888653559 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082P05AtanRatio) = q11EdgeS005G001082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082P05AtanUp_exact : rup q11EdgeS005G001082P05AtanRatio = q11EdgeS005G001082P05AtanUp := by
  have hBridge1 : q11EdgeS005G001082P05AtanRatio = N3.frac (840953192110902845866) (10765540904617951422933) := by simp only [q11EdgeS005G001082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (10765540904617951422933 : Nat) := by decide +kernel
  have hInt3 : ((85888653560 : Int)-1) * 10765540904617951422933 < (840953192110902845866 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (840953192110902845866 : Int) * 1099511627776 ≤ (85888653560 : Int) * 10765540904617951422933 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082P05AtanRatio) = N3.frac (85888653560) 1099511627776 := root129_rup_cert (85888653560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P05AtanUp = N3.frac (10736081695) (137438953472) := by simp only [q11EdgeS005G001082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (85888653560 : Int) * 137438953472 = (10736081695 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082P05AtanRatio) = q11EdgeS005G001082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082P05AtanH0 : Rat := ((8929362974070201067411338465972445147354311604559088013997875375181119087954144373764583811913804835221427436070744042218133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G001082P05AtanH1 : Rat := ((2458071796057088318223939730584377830819685336191825919738200305854867773981540489197521255234897147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G001082P05AtanH2 : Rat := ((1219113476989396817473912650786251655087899469813031812511143411972399333493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G001082P05AtanH3 : Rat := ((144005398466923582929285413142562253664016543453855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G001082P05AtanH4 : Rat := ((13231792268469319611469607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G001082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P05AtanP1 : Rat := ((7376860810177923366481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G001082P05AtanP2 : Rat := ((54418075412738887918785569743559932234323361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G001082P05AtanP3 : Rat := ((401434567877540324225923168725923482275573537640897450526262662641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G001082P05AtanP4 : Rat := ((2961326931626536686715523686881387058047179331678276834388247957066366797250341510336321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G001082P05AtanP5 : Rat := ((21845296588040237297184837820717292912082265664406010616348049381036876580425878780022559040125986290848256401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G001082P05AtanP6 : Rat := ((161149712287027529931423175468056426981602473356855948310810784382987362690822187685753706400251040685099559744606720989994977094881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G001082P05AtanH6_exact : hsum (-q11EdgeS005G001082P05AtanDown ^ 2) 6 0 = q11EdgeS005G001082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge8 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (-7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082P05AtanH5_exact : hsum (-q11EdgeS005G001082P05AtanDown ^ 2) 5 1 = q11EdgeS005G001082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge8 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (-7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7376860810177923366481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH6)) = q11EdgeS005G001082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P05AtanDown ^ 2) 5 0 q11EdgeS005G001082P05AtanH6 q11EdgeS005G001082P05AtanH5 q11EdgeS005G001082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3a9b243418e285fa : q11EdgeS005G001082P05AtanH4 = N3.frac (13231792268469319611469607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanH4_exact : hsum (-q11EdgeS005G001082P05AtanDown ^ 2) 4 2 = q11EdgeS005G001082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge8 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (-7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P05AtanH4 = N3.frac (13231792268469319611469607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a9b243418e285fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7376860810177923366481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7376860810177923366481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH5) = N3.frac (-7376860810177923366481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7376860810177923366481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13231792268469319611469607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH5)) = N3.frac (13231792268469319611469607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13231792268469319611469607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13231792268469319611469607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH5)) = q11EdgeS005G001082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P05AtanDown ^ 2) 4 1 q11EdgeS005G001082P05AtanH5 q11EdgeS005G001082P05AtanH4 q11EdgeS005G001082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4b825697ffa6897c : q11EdgeS005G001082P05AtanH3 = N3.frac (144005398466923582929285413142562253664016543453855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanH3_exact : hsum (-q11EdgeS005G001082P05AtanDown ^ 2) 3 3 = q11EdgeS005G001082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge8 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (-7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P05AtanH3 = N3.frac (144005398466923582929285413142562253664016543453855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b825697ffa6897c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P05AtanH4 = N3.frac (13231792268469319611469607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a9b243418e285fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7376860810177923366481 : Int) * (13231792268469319611469607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-97609089833686567554197899478537897417254042967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH4) = N3.frac (-97609089833686567554197899478537897417254042967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-97609089833686567554197899478537897417254042967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144005398466923582929285413142562253664016543453855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH4)) = N3.frac (144005398466923582929285413142562253664016543453855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144005398466923582929285413142562253664016543453855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144005398466923582929285413142562253664016543453855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH4)) = q11EdgeS005G001082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P05AtanDown ^ 2) 3 2 q11EdgeS005G001082P05AtanH4 q11EdgeS005G001082P05AtanH3 q11EdgeS005G001082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cad6c28a2d9667ff : q11EdgeS005G001082P05AtanH2 = N3.frac (1219113476989396817473912650786251655087899469813031812511143411972399333493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanH2_exact : hsum (-q11EdgeS005G001082P05AtanDown ^ 2) 2 4 = q11EdgeS005G001082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge8 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (-7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P05AtanH2 = N3.frac (1219113476989396817473912650786251655087899469813031812511143411972399333493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cad6c28a2d9667ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P05AtanH3 = N3.frac (144005398466923582929285413142562253664016543453855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b825697ffa6897c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7376860810177923366481 : Int) * (144005398466923582929285413142562253664016543453855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1062307780404704585462503445718175276109374144354425093425937104677234255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH3) = N3.frac (-1062307780404704585462503445718175276109374144354425093425937104677234255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1062307780404704585462503445718175276109374144354425093425937104677234255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219113476989396817473912650786251655087899469813031812511143411972399333493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH3)) = N3.frac (1219113476989396817473912650786251655087899469813031812511143411972399333493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219113476989396817473912650786251655087899469813031812511143411972399333493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219113476989396817473912650786251655087899469813031812511143411972399333493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH3)) = q11EdgeS005G001082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P05AtanDown ^ 2) 2 3 q11EdgeS005G001082P05AtanH3 q11EdgeS005G001082P05AtanH2 q11EdgeS005G001082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_61a86dae3e2cfa35 : q11EdgeS005G001082P05AtanH1 = N3.frac (2458071796057088318223939730584377830819685336191825919738200305854867773981540489197521255234897147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanH1_exact : hsum (-q11EdgeS005G001082P05AtanDown ^ 2) 1 5 = q11EdgeS005G001082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge8 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (-7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P05AtanH1 = N3.frac (2458071796057088318223939730584377830819685336191825919738200305854867773981540489197521255234897147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61a86dae3e2cfa35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P05AtanH2 = N3.frac (1219113476989396817473912650786251655087899469813031812511143411972399333493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cad6c28a2d9667ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7376860810177923366481 : Int) * (1219113476989396817473912650786251655087899469813031812511143411972399333493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8993230431562826942310340041454861546438387130108029550632751179796009295099346078999955176848133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH2) = N3.frac (-8993230431562826942310340041454861546438387130108029550632751179796009295099346078999955176848133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8993230431562826942310340041454861546438387130108029550632751179796009295099346078999955176848133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458071796057088318223939730584377830819685336191825919738200305854867773981540489197521255234897147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH2)) = N3.frac (2458071796057088318223939730584377830819685336191825919738200305854867773981540489197521255234897147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458071796057088318223939730584377830819685336191825919738200305854867773981540489197521255234897147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458071796057088318223939730584377830819685336191825919738200305854867773981540489197521255234897147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH2)) = q11EdgeS005G001082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P05AtanDown ^ 2) 1 4 q11EdgeS005G001082P05AtanH2 q11EdgeS005G001082P05AtanH1 q11EdgeS005G001082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_61bc0b6f52937654 : q11EdgeS005G001082P05AtanH0 = N3.frac (8929362974070201067411338465972445147354311604559088013997875375181119087954144373764583811913804835221427436070744042218133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanH0_exact : hsum (-q11EdgeS005G001082P05AtanDown ^ 2) 0 6 = q11EdgeS005G001082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge8 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (-7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P05AtanH0 = N3.frac (8929362974070201067411338465972445147354311604559088013997875375181119087954144373764583811913804835221427436070744042218133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_61bc0b6f52937654
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P05AtanH1 = N3.frac (2458071796057088318223939730584377830819685336191825919738200305854867773981540489197521255234897147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61a86dae3e2cfa35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7376860810177923366481 : Int) * (2458071796057088318223939730584377830819685336191825919738200305854867773981540489197521255234897147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18132853500937195746421465017990997198118967594171457960359295232224922334210365627137337201872750703977054814826022329707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH1) = N3.frac (-18132853500937195746421465017990997198118967594171457960359295232224922334210365627137337201872750703977054814826022329707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18132853500937195746421465017990997198118967594171457960359295232224922334210365627137337201872750703977054814826022329707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8929362974070201067411338465972445147354311604559088013997875375181119087954144373764583811913804835221427436070744042218133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH1)) = N3.frac (8929362974070201067411338465972445147354311604559088013997875375181119087954144373764583811913804835221427436070744042218133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8929362974070201067411338465972445147354311604559088013997875375181119087954144373764583811913804835221427436070744042218133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8929362974070201067411338465972445147354311604559088013997875375181119087954144373764583811913804835221427436070744042218133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P05AtanDown ^ 2)) * q11EdgeS005G001082P05AtanH1)) = q11EdgeS005G001082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P05AtanDown ^ 2) 0 5 q11EdgeS005G001082P05AtanH1 q11EdgeS005G001082P05AtanH0 q11EdgeS005G001082P05AtanH1_exact hBridge33
theorem q11EdgeS005G001082P05AtanP0_exact : (q11EdgeS005G001082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G001082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_75eaec3ee9853921 : q11EdgeS005G001082P05AtanP1 = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanP1_exact : (q11EdgeS005G001082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G001082P05AtanP1 = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_75eaec3ee9853921
  have hBridge2 : q11EdgeS005G001082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge10 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7376860810177923366481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P05AtanP0 * (q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7376860810177923366481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7376860810177923366481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P05AtanP0 * (q11EdgeS005G001082P05AtanDown ^ 2)) = q11EdgeS005G001082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P05AtanDown ^ 2) 0 q11EdgeS005G001082P05AtanP0 q11EdgeS005G001082P05AtanP1 q11EdgeS005G001082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9eb82f89170f2572 : q11EdgeS005G001082P05AtanP2 = N3.frac (54418075412738887918785569743559932234323361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanP2_exact : (q11EdgeS005G001082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G001082P05AtanP2 = N3.frac (54418075412738887918785569743559932234323361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9eb82f89170f2572
  have hBridge2 : q11EdgeS005G001082P05AtanP1 = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_75eaec3ee9853921
  have hBridge3 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge10 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7376860810177923366481 : Int) * (7376860810177923366481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (54418075412738887918785569743559932234323361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P05AtanP1 * (q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (54418075412738887918785569743559932234323361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54418075412738887918785569743559932234323361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (54418075412738887918785569743559932234323361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P05AtanP1 * (q11EdgeS005G001082P05AtanDown ^ 2)) = q11EdgeS005G001082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P05AtanDown ^ 2) 1 q11EdgeS005G001082P05AtanP1 q11EdgeS005G001082P05AtanP2 q11EdgeS005G001082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c5d61cd425b2ec1 : q11EdgeS005G001082P05AtanP3 = N3.frac (401434567877540324225923168725923482275573537640897450526262662641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanP3_exact : (q11EdgeS005G001082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G001082P05AtanP3 = N3.frac (401434567877540324225923168725923482275573537640897450526262662641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c5d61cd425b2ec1
  have hBridge2 : q11EdgeS005G001082P05AtanP2 = N3.frac (54418075412738887918785569743559932234323361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9eb82f89170f2572
  have hBridge3 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge10 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54418075412738887918785569743559932234323361 : Int) * (7376860810177923366481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (401434567877540324225923168725923482275573537640897450526262662641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P05AtanP2 * (q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (401434567877540324225923168725923482275573537640897450526262662641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (401434567877540324225923168725923482275573537640897450526262662641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (401434567877540324225923168725923482275573537640897450526262662641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P05AtanP2 * (q11EdgeS005G001082P05AtanDown ^ 2)) = q11EdgeS005G001082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P05AtanDown ^ 2) 2 q11EdgeS005G001082P05AtanP2 q11EdgeS005G001082P05AtanP3 q11EdgeS005G001082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_18743a426e5e497b : q11EdgeS005G001082P05AtanP4 = N3.frac (2961326931626536686715523686881387058047179331678276834388247957066366797250341510336321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanP4_exact : (q11EdgeS005G001082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G001082P05AtanP4 = N3.frac (2961326931626536686715523686881387058047179331678276834388247957066366797250341510336321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18743a426e5e497b
  have hBridge2 : q11EdgeS005G001082P05AtanP3 = N3.frac (401434567877540324225923168725923482275573537640897450526262662641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c5d61cd425b2ec1
  have hBridge3 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge10 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (401434567877540324225923168725923482275573537640897450526262662641 : Int) * (7376860810177923366481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2961326931626536686715523686881387058047179331678276834388247957066366797250341510336321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P05AtanP3 * (q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (2961326931626536686715523686881387058047179331678276834388247957066366797250341510336321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2961326931626536686715523686881387058047179331678276834388247957066366797250341510336321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2961326931626536686715523686881387058047179331678276834388247957066366797250341510336321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P05AtanP3 * (q11EdgeS005G001082P05AtanDown ^ 2)) = q11EdgeS005G001082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P05AtanDown ^ 2) 3 q11EdgeS005G001082P05AtanP3 q11EdgeS005G001082P05AtanP4 q11EdgeS005G001082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0b413350b3816759 : q11EdgeS005G001082P05AtanP5 = N3.frac (21845296588040237297184837820717292912082265664406010616348049381036876580425878780022559040125986290848256401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanP5_exact : (q11EdgeS005G001082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G001082P05AtanP5 = N3.frac (21845296588040237297184837820717292912082265664406010616348049381036876580425878780022559040125986290848256401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b413350b3816759
  have hBridge2 : q11EdgeS005G001082P05AtanP4 = N3.frac (2961326931626536686715523686881387058047179331678276834388247957066366797250341510336321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18743a426e5e497b
  have hBridge3 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge10 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2961326931626536686715523686881387058047179331678276834388247957066366797250341510336321 : Int) * (7376860810177923366481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (21845296588040237297184837820717292912082265664406010616348049381036876580425878780022559040125986290848256401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P05AtanP4 * (q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (21845296588040237297184837820717292912082265664406010616348049381036876580425878780022559040125986290848256401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21845296588040237297184837820717292912082265664406010616348049381036876580425878780022559040125986290848256401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (21845296588040237297184837820717292912082265664406010616348049381036876580425878780022559040125986290848256401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P05AtanP4 * (q11EdgeS005G001082P05AtanDown ^ 2)) = q11EdgeS005G001082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P05AtanDown ^ 2) 4 q11EdgeS005G001082P05AtanP4 q11EdgeS005G001082P05AtanP5 q11EdgeS005G001082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a69dacceda508389 : q11EdgeS005G001082P05AtanP6 = N3.frac (161149712287027529931423175468056426981602473356855948310810784382987362690822187685753706400251040685099559744606720989994977094881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanP6_exact : (q11EdgeS005G001082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G001082P05AtanP6 = N3.frac (161149712287027529931423175468056426981602473356855948310810784382987362690822187685753706400251040685099559744606720989994977094881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a69dacceda508389
  have hBridge2 : q11EdgeS005G001082P05AtanP5 = N3.frac (21845296588040237297184837820717292912082265664406010616348049381036876580425878780022559040125986290848256401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b413350b3816759
  have hBridge3 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85888653559 : Int) * (85888653559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7376860810177923366481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P05AtanDown ^ 2) = (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanDown) := pow_two q11EdgeS005G001082P05AtanDown
  have hBridge10 : (q11EdgeS005G001082P05AtanDown ^ 2) = N3.frac (7376860810177923366481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21845296588040237297184837820717292912082265664406010616348049381036876580425878780022559040125986290848256401 : Int) * (7376860810177923366481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (161149712287027529931423175468056426981602473356855948310810784382987362690822187685753706400251040685099559744606720989994977094881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P05AtanP5 * (q11EdgeS005G001082P05AtanDown ^ 2)) = N3.frac (161149712287027529931423175468056426981602473356855948310810784382987362690822187685753706400251040685099559744606720989994977094881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161149712287027529931423175468056426981602473356855948310810784382987362690822187685753706400251040685099559744606720989994977094881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (161149712287027529931423175468056426981602473356855948310810784382987362690822187685753706400251040685099559744606720989994977094881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P05AtanP5 * (q11EdgeS005G001082P05AtanDown ^ 2)) = q11EdgeS005G001082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P05AtanDown ^ 2) 5 q11EdgeS005G001082P05AtanP5 q11EdgeS005G001082P05AtanP6 q11EdgeS005G001082P05AtanP5_exact hBridge19
def q11EdgeS005G001082P05AtanSeries : QI := ⟨((12053114359148520172888583085792706903479100387077709297634631071974133991370053122295356963428791771748282515540311886078349820594040686500371509703027284065201 : Rat) / (45045 * 2 ^ 520)), ((12053114359289235253995008544374592006966582568313422538578837272845855730592667893413224961651836554540795774124190830080308854610168382243848517469804752192591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G001082P05AtanShifted : QI := ⟨((7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G001082P05AtanPositive : QI := ⟨((7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G001082P05AtanValue : QI := ⟨((595500530259 : Rat) / 1099511627776), ((595500530261 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aa89bdc63a3e642b : q11EdgeS005G001082P05AtanSeries.lo = N3.frac (12053114359148520172888583085792706903479100387077709297634631071974133991370053122295356963428791771748282515540311886078349820594040686500371509703027284065201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18ef802db25fa963 : q11EdgeS005G001082P05AtanSeries.hi = N3.frac (12053114359289235253995008544374592006966582568313422538578837272845855730592667893413224961651836554540795774124190830080308854610168382243848517469804752192591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanSeries_exact : atser q11EdgeS005G001082P05AtanRatio = q11EdgeS005G001082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082P05AtanRatio q11EdgeS005G001082P05AtanDown q11EdgeS005G001082P05AtanUp q11EdgeS005G001082P05AtanH0 q11EdgeS005G001082P05AtanP6 q11EdgeS005G001082P05AtanSeries
    q11EdgeS005G001082P05AtanDown_exact q11EdgeS005G001082P05AtanUp_exact q11EdgeS005G001082P05AtanH0_exact q11EdgeS005G001082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P05AtanDown = N3.frac (85888653559) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P05AtanUp = N3.frac (10736081695) (137438953472) := by simp only [q11EdgeS005G001082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P05AtanH0 = N3.frac (8929362974070201067411338465972445147354311604559088013997875375181119087954144373764583811913804835221427436070744042218133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_61bc0b6f52937654
  have hBridge7 : q11EdgeS005G001082P05AtanP6 = N3.frac (161149712287027529931423175468056426981602473356855948310810784382987362690822187685753706400251040685099559744606720989994977094881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a69dacceda508389
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (85888653559 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G001082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (85888653559 : Int) * (8929362974070201067411338465972445147354311604559088013997875375181119087954144373764583811913804835221427436070744042218133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (766930962982477399624364454452397851301245174828908915379252860660988284223215556196535347645284400261872262110137755257436495144785347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanH0) = N3.frac (766930962982477399624364454452397851301245174828908915379252860660988284223215556196535347645284400261872262110137755257436495144785347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (85888653559 : Int) * (161149712287027529931423175468056426981602473356855948310810784382987362690822187685753706400251040685099559744606720989994977094881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (13840931809753033088175508145599566128086234900804528321935638714271449167627108907012176048811362624031730100327949177812652092852374481331479 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanP6) = N3.frac (13840931809753033088175508145599566128086234900804528321935638714271449167627108907012176048811362624031730100327949177812652092852374481331479) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (13840931809753033088175508145599566128086234900804528321935638714271449167627108907012176048811362624031730100327949177812652092852374481331479 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (13840931809753033088175508145599566128086234900804528321935638714271449167627108907012176048811362624031730100327949177812652092852374481331479 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanP6) / (13 : Rat)) = N3.frac (13840931809753033088175508145599566128086234900804528321935638714271449167627108907012176048811362624031730100327949177812652092852374481331479) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((766930962982477399624364454452397851301245174828908915379252860660988284223215556196535347645284400261872262110137755257436495144785347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (13840931809753033088175508145599566128086234900804528321935638714271449167627108907012176048811362624031730100327949177812652092852374481331479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12053114359148520172888583085792706903479100387077709297634631071974133991370053122295356963428791771748282515540311886078349820594040686500371509703027284065201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanH0) - ((q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanP6) / (13 : Rat))) = N3.frac (12053114359148520172888583085792706903479100387077709297634631071974133991370053122295356963428791771748282515540311886078349820594040686500371509703027284065201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((766930962982477399624364454452397851301245174828908915379252860660988284223215556196535347645284400261872262110137755257436495144785347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (13840931809753033088175508145599566128086234900804528321935638714271449167627108907012176048811362624031730100327949177812652092852374481331479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12053114359148616090546024674312007959750549392070976935242493647355405005346343023438088619293517366128300778283296425967945093281842928179374976658182911214671 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanH0) + ((q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanP6) / (13 : Rat))) = N3.frac (12053114359148616090546024674312007959750549392070976935242493647355405005346343023438088619293517366128300778283296425967945093281842928179374976658182911214671) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((10736081695 : Int) * 1099511627776 - (85888653559 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G001082P05AtanUp - q11EdgeS005G001082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12053114359148616090546024674312007959750549392070976935242493647355405005346343023438088619293517366128300778283296425967945093281842928179374976658182911214671 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12053114359289235253995008544374592006966582568313422538578837272845855730592667893413224961651836554540795774124190830080308854610168382243848517469804752192591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanH0) + ((q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P05AtanUp - q11EdgeS005G001082P05AtanDown)) = N3.frac (12053114359289235253995008544374592006966582568313422538578837272845855730592667893413224961651836554540795774124190830080308854610168382243848517469804752192591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G001082P05AtanSeries.lo = N3.frac (12053114359148520172888583085792706903479100387077709297634631071974133991370053122295356963428791771748282515540311886078349820594040686500371509703027284065201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa89bdc63a3e642b
  have hBridge52 : q11EdgeS005G001082P05AtanSeries.hi = N3.frac (12053114359289235253995008544374592006966582568313422538578837272845855730592667893413224961651836554540795774124190830080308854610168382243848517469804752192591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18ef802db25fa963
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12053114359148520172888583085792706903479100387077709297634631071974133991370053122295356963428791771748282515540311886078349820594040686500371509703027284065201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12053114359148520172888583085792706903479100387077709297634631071974133991370053122295356963428791771748282515540311886078349820594040686500371509703027284065201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanH0) - ((q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanP6) / (13 : Rat))) = q11EdgeS005G001082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12053114359289235253995008544374592006966582568313422538578837272845855730592667893413224961651836554540795774124190830080308854610168382243848517469804752192591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12053114359289235253995008544374592006966582568313422538578837272845855730592667893413224961651836554540795774124190830080308854610168382243848517469804752192591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanH0) + ((q11EdgeS005G001082P05AtanDown * q11EdgeS005G001082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P05AtanUp - q11EdgeS005G001082P05AtanDown)) = q11EdgeS005G001082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fef345ee6351453d : q11EdgeS005G001082P05AtanShifted.lo = N3.frac (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0099d82716c439b0 : q11EdgeS005G001082P05AtanShifted.hi = N3.frac (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanShifted_exact : atanS q11EdgeS005G001082P05AtanReduced = q11EdgeS005G001082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082P05AtanReduced q11EdgeS005G001082P05AtanRatio q11EdgeS005G001082P05AtanIndex q11EdgeS005G001082P05AtanSeries q11EdgeS005G001082P05AtanShifted
    q11EdgeS005G001082P05AtanIndex_exact q11EdgeS005G001082P05AtanRatio_exact q11EdgeS005G001082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P05AtanSeries.lo = N3.frac (12053114359148520172888583085792706903479100387077709297634631071974133991370053122295356963428791771748282515540311886078349820594040686500371509703027284065201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa89bdc63a3e642b
  have hBridge9 : q11EdgeS005G001082P05AtanSeries.hi = N3.frac (12053114359289235253995008544374592006966582568313422538578837272845855730592667893413224961651836554540795774124190830080308854610168382243848517469804752192591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18ef802db25fa963
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12053114359148520172888583085792706903479100387077709297634631071974133991370053122295356963428791771748282515540311886078349820594040686500371509703027284065201 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G001082P05AtanSeries.lo) = N3.frac (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12053114359289235253995008544374592006966582568313422538578837272845855730592667893413224961651836554540795774124190830080308854610168382243848517469804752192591 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G001082P05AtanSeries.hi) = N3.frac (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082P05AtanShifted.lo = N3.frac (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fef345ee6351453d
  have hBridge21 : q11EdgeS005G001082P05AtanShifted.hi = N3.frac (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0099d82716c439b0
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G001082P05AtanSeries.lo) = q11EdgeS005G001082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G001082P05AtanSeries.hi) = q11EdgeS005G001082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ef2ee2c712453ca0 : q11EdgeS005G001082P05AtanPositive.lo = N3.frac (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aee96141834dacab : q11EdgeS005G001082P05AtanPositive.hi = N3.frac (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P05AtanPositive_exact : atanP q11EdgeS005G001082P05AtanMagnitude = q11EdgeS005G001082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082P05AtanMagnitude q11EdgeS005G001082P05AtanReduced q11EdgeS005G001082P05AtanShifted q11EdgeS005G001082P05AtanPositive
    q11EdgeS005G001082P05AtanReduced_exact q11EdgeS005G001082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P05AtanMagnitude = N3.frac (2489489457767951422933) (4138025723425000000000) := by simp only [q11EdgeS005G001082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4138025723425000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2489489457767951422933 : Int) * 1 ≤ (1 : Int) * 4138025723425000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G001082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P05AtanShifted.lo = N3.frac (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fef345ee6351453d
  have hBridge10 : q11EdgeS005G001082P05AtanShifted.hi = N3.frac (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0099d82716c439b0
  have hBridge11 : q11EdgeS005G001082P05AtanPositive.lo = N3.frac (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef2ee2c712453ca0
  have hBridge12 : q11EdgeS005G001082P05AtanPositive.hi = N3.frac (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aee96141834dacab
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G001082P05AtanShifted.lo = q11EdgeS005G001082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G001082P05AtanShifted.hi = q11EdgeS005G001082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G001082P05AtanValue_exact : atanI q11EdgeS005G001082P05AtanArgument = q11EdgeS005G001082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082P05AtanArgument q11EdgeS005G001082P05AtanMagnitude q11EdgeS005G001082P05AtanPositive q11EdgeS005G001082P05AtanValue
    q11EdgeS005G001082P05AtanMagnitude_exact q11EdgeS005G001082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P05AtanArgument = N3.frac (2489489457767951422933) (4138025723425000000000) := by simp only [q11EdgeS005G001082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4138025723425000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4138025723425000000000 ≤ (2489489457767951422933 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P05AtanPositive.lo = N3.frac (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef2ee2c712453ca0
  have hBridge10 : q11EdgeS005G001082P05AtanPositive.hi = N3.frac (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aee96141834dacab
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (595500530259 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4763023846228010123106419023457155241610125718091115381855027773021191298859800640643069656603424077132044413911838184805223184682328004380133633542571781924392176848667148288 rfl
  have hInt13 : (7985952987527113881312612274610452305756714502510269805221147775049400362170951456945723589785149841030907246553284629460150237465326804901184783906322074686875091638216319713 : Int) * 1099511627776 < ((595500530259 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9981964147040160930367993965902765139549738378309869962372458194567843387045055891828620474278611198754124654740756155055795947428612748628584718983772410075607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS005G001082P05AtanPositive.lo) = N3.frac (595500530259) 1099511627776 := root129_rdn_cert (595500530259 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((595500530261 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 954616311559448597088748789328460598777878116388833340333395605436658003677583484870378766269464416194960239332903688750534283885719049706927916258029667846031576263406125055 rfl
  have hInt17 : (1597190597508106703441115859003095114334195875240804875039593878767417901553027677985392856281216645971578399233040740784158709415318823263726529072476517564893838108988376531 : Int) * 1099511627776 ≤ (595500530261 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1994381287094185613606133808543523477454094702891363728512101588081148933503387821623959259906942638982273574397615179221669542536469100894815754247239170553968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS005G001082P05AtanPositive.hi) = N3.frac (595500530261) 1099511627776 := root129_rup_cert (595500530261 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082P05AtanValue.lo = N3.frac (595500530259) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082P05AtanValue.hi = N3.frac (595500530261) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (595500530259 : Int) * 1099511627776 = (595500530259 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082P05AtanPositive.lo) = q11EdgeS005G001082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (595500530261 : Int) * 1099511627776 = (595500530261 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082P05AtanPositive.hi) = q11EdgeS005G001082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082P05 : EV := ⟨⟨((12434704847 : Rat) / 137438953472), ((24869409695 : Rat) / 274877906944)⟩, ⟨((261759544345 : Rat) / 1099511627776), ((523519088693 : Rat) / 2199023255552)⟩, ⟨((595500530259 : Rat) / 1099511627776), ((595500530261 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G001082P05AtU_exact : edge q11EdgeS005G001082P05U q11EdgeS005G001082Y = q11EdgeS005G001082P05 := by
  refine q11Edge082_exact q11EdgeS005G001082P05U q11EdgeS005G001082Y q11EdgeS005G001082P05LogArgument q11EdgeS005G001082P05AtanArgument q11EdgeS005G001082P05LogValue q11EdgeS005G001082P05AtanValue q11EdgeS005G001082P05
    q11EdgeS005G001082P05LogArgument_exact q11EdgeS005G001082P05AtanArgument_exact q11EdgeS005G001082P05LogValue_exact q11EdgeS005G001082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P05U = N3.frac (2489489457767951422933) (3806096900343395022500) := by simp only [q11EdgeS005G001082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (3806096900343395022500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 3806096900343395022500 ≤ (2489489457767951422933 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082P05LogValue.lo = N3.frac (261759544345) (549755813888) := by simp only [q11EdgeS005G001082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082P05LogValue.hi = N3.frac (523519088693) (1099511627776) := by simp only [q11EdgeS005G001082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (261759544345 : Int) * (1099511627776 : Int) = (261759544345 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.lo) = N3.frac (261759544345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (523519088693 : Int) * (2199023255552 : Int) = (523519088693 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.hi) = N3.frac (523519088693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082P05AtanValue.lo = N3.frac (595500530259) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082P05AtanValue.hi = N3.frac (595500530261) (1099511627776) := by simp only [q11EdgeS005G001082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((261759544345 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-837752083431 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.lo) - (1 : Rat)) = N3.frac (-837752083431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2489489457767951422933 : Int) * (-837752083431 : Int) * (4184847798369754314559151144960000 : Int) = (-2085574979924611791502921782723123 : Int) * 3806096900343395022500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2085574979924611791502921782723123) (4184847798369754314559151144960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (595500530259 : Int) * (13077649369905482232997347328 : Int) = (7700614101640529930053359375 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082P05AtanValue.lo) = N3.frac (7700614101640529930053359375) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-2085574979924611791502921782723123 : Int) * 13077649369905482232997347328 + (7700614101640529930053359375 : Int) * 4184847798369754314559151144960000) * (4184847798369754314559151144960000 : Int) = (378621532600357786114153217276877 : Int) * 4184847798369754314559151144960000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P05AtanValue.lo)) = N3.frac (378621532600357786114153217276877) (4184847798369754314559151144960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((523519088693 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1675504166859 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1675504166859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2489489457767951422933 : Int) * (-1675504166859 : Int) * (8369695596739508629118302289920000 : Int) = (-4171149959841755114632539711177447 : Int) * 3806096900343395022500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4171149959841755114632539711177447) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (595500530261 : Int) * (13077649369905482232997347328 : Int) = (7700614101666392590824765625 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082P05AtanValue.hi) = N3.frac (7700614101666392590824765625) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-4171149959841755114632539711177447 : Int) * 13077649369905482232997347328 + (7700614101666392590824765625 : Int) * 8369695596739508629118302289920000) * (8369695596739508629118302289920000 : Int) = (757243065224736143495310288822553 : Int) * 8369695596739508629118302289920000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P05AtanValue.hi)) = N3.frac (757243065224736143495310288822553) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4184847798369754314559151144960000 : Nat) := by decide +kernel
  have hInt79 : (99477638776 : Int) * 4184847798369754314559151144960000 ≤ (378621532600357786114153217276877 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (378621532600357786114153217276877 : Int) * 1099511627776 < ((99477638776 : Int)+1) * 4184847798369754314559151144960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P05AtanValue.lo))) = N3.frac (99477638776) 1099511627776 := root129_rdn_cert (99477638776 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8369695596739508629118302289920000 : Nat) := by decide +kernel
  have hInt83 : ((99477638780 : Int)-1) * 8369695596739508629118302289920000 < (757243065224736143495310288822553 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (757243065224736143495310288822553 : Int) * 1099511627776 ≤ (99477638780 : Int) * 8369695596739508629118302289920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P05AtanValue.hi))) = N3.frac (99477638780) 1099511627776 := root129_rup_cert (99477638780 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082P05.g.lo = N3.frac (12434704847) (137438953472) := by simp only [q11EdgeS005G001082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (99477638776 : Int) * 137438953472 = (12434704847 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P05AtanValue.lo))) = q11EdgeS005G001082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082P05.g.hi = N3.frac (24869409695) (274877906944) := by simp only [q11EdgeS005G001082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (99477638780 : Int) * 274877906944 = (24869409695 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P05AtanValue.hi))) = q11EdgeS005G001082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082P05.l.lo = N3.frac (261759544345) (1099511627776) := by simp only [q11EdgeS005G001082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (261759544345 : Int) * 1099511627776 = (261759544345 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.lo) = q11EdgeS005G001082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082P05.l.hi = N3.frac (523519088693) (2199023255552) := by simp only [q11EdgeS005G001082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (523519088693 : Int) * 2199023255552 = (523519088693 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P05LogValue.hi) = q11EdgeS005G001082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082P05.a.lo = N3.frac (595500530259) (1099511627776) := by simp only [q11EdgeS005G001082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (595500530259 : Int) * 1099511627776 = (595500530259 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082P05AtanValue.lo = q11EdgeS005G001082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082P05.a.hi = N3.frac (595500530261) (1099511627776) := by simp only [q11EdgeS005G001082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (595500530261 : Int) * 1099511627776 = (595500530261 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082P05AtanValue.hi = q11EdgeS005G001082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082P05_exact : edge (q11EdgeS005G001082X - pinnedEdge 5) q11EdgeS005G001082Y = q11EdgeS005G001082P05 := by
  rw [q11EdgeS005G001082P05U_exact]
  exact q11EdgeS005G001082P05AtU_exact

end Li2Lean.P0.Q11Data
end
