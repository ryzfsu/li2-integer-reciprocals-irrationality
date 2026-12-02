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

def q11EdgeS005G001082P01U : Rat := ((4392537907939648934183 : Rat) / 3806096900343395022500)
def q11EdgeS005G001082P01LogArgument : Rat := ((36417646160413822368955516269473247865877489 : Rat) / 14486373614803599461343280641477775506250000)
def q11EdgeS005G001082P01AtanArgument : Rat := ((4392537907939648934183 : Rat) / 4138025723425000000000)
theorem q11EdgeS005G001082P01U_exact : q11EdgeS005G001082X - pinnedEdge 1 = q11EdgeS005G001082P01U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 32 - (12 : Int) * 7612193800686790045000) * (3806096900343395022500 : Int) = (4392537907939648934183 : Int) * 7612193800686790045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X - pinnedEdge 1) = N3.frac (4392537907939648934183) (3806096900343395022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082P01U = N3.frac (4392537907939648934183) (3806096900343395022500) := by simp only [q11EdgeS005G001082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4392537907939648934183 : Int) * 3806096900343395022500 = (4392537907939648934183 : Int) * 3806096900343395022500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X - pinnedEdge 1) = q11EdgeS005G001082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082P01LogArgument_exact : q11EdgeS005G001082P01U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082P01LogArgument := by
  have hBridge1 : q11EdgeS005G001082P01U = N3.frac (4392537907939648934183) (3806096900343395022500) := by simp only [q11EdgeS005G001082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4392537907939648934183 : Int) * (4392537907939648934183 : Int) * (14486373614803599461343280641477775506250000 : Int) = (19294389272686827775224891269473247865877489 : Int) * 3806096900343395022500 * 3806096900343395022500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P01U * q11EdgeS005G001082P01U) = N3.frac (19294389272686827775224891269473247865877489) (14486373614803599461343280641477775506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01U ^ 2) = (q11EdgeS005G001082P01U * q11EdgeS005G001082P01U) := pow_two q11EdgeS005G001082P01U
  have hBridge8 : (q11EdgeS005G001082P01U ^ 2) = N3.frac (19294389272686827775224891269473247865877489) (14486373614803599461343280641477775506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((19294389272686827775224891269473247865877489 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 14486373614803599461343280641477775506250000) * (14486373614803599461343280641477775506250000 : Int) = (36417646160413822368955516269473247865877489 : Int) * 14486373614803599461343280641477775506250000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082P01U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (36417646160413822368955516269473247865877489) (14486373614803599461343280641477775506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082P01LogArgument = N3.frac (36417646160413822368955516269473247865877489) (14486373614803599461343280641477775506250000) := by simp only [q11EdgeS005G001082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36417646160413822368955516269473247865877489 : Int) * 14486373614803599461343280641477775506250000 = (36417646160413822368955516269473247865877489 : Int) * 14486373614803599461343280641477775506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082P01U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082P01AtanArgument_exact : q11EdgeS005G001082P01U / q11EdgeS005G001082Y = q11EdgeS005G001082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G001082P01U = N3.frac (4392537907939648934183) (3806096900343395022500) := by simp only [q11EdgeS005G001082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4392537907939648934183 : Int) * 1522438760137358009 * (4138025723425000000000 : Int) = (4392537907939648934183 : Int) * 3806096900343395022500 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P01U / q11EdgeS005G001082Y) = N3.frac (4392537907939648934183) (4138025723425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082P01AtanArgument = N3.frac (4392537907939648934183) (4138025723425000000000) := by simp only [q11EdgeS005G001082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4392537907939648934183 : Int) * 4138025723425000000000 = (4392537907939648934183 : Int) * 4138025723425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P01U / q11EdgeS005G001082Y) = q11EdgeS005G001082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082P01LogK : Int := 1
def q11EdgeS005G001082P01LogDown : Rat := ((345511120263 : Rat) / 274877906944)
def q11EdgeS005G001082P01LogUp : Rat := ((1382044481053 : Rat) / 1099511627776)
def q11EdgeS005G001082P01LogY : Rat := ((70633213319 : Rat) / 620389027207)
theorem q11EdgeS005G001082P01LogK_exact : logRed q11EdgeS005G001082P01LogArgument = q11EdgeS005G001082P01LogK := by
  have hBridge1 : q11EdgeS005G001082P01LogArgument = N3.frac (36417646160413822368955516269473247865877489) (14486373614803599461343280641477775506250000) := by simp only [q11EdgeS005G001082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (14486373614803599461343280641477775506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1847057374056778365075687264836673117486591 : Int) * 36417646160413822368955516269473247865877489 + (4643362353822242681020872755945153000803345 : Int) * 14486373614803599461343280641477775506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082P01LogArgument.num = (36417646160413822368955516269473247865877489 : Int) ∧ q11EdgeS005G001082P01LogArgument.den = (14486373614803599461343280641477775506250000 : Nat) := N3.canonical hInt2 (-1847057374056778365075687264836673117486591) (4643362353822242681020872755945153000803345) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 36417646160413822368955516269473247865877489 := by decide +kernel
  have hInt6 : (36417646160413822368955516269473247865877489 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 36417646160413822368955516269473247865877489 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (36417646160413822368955516269473247865877489 : Int) * 1 * (28972747229607198922686561282955551012500000 : Int) = (36417646160413822368955516269473247865877489 : Int) * 14486373614803599461343280641477775506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P01LogArgument / pow2z (1 : Int)) = N3.frac (36417646160413822368955516269473247865877489) (28972747229607198922686561282955551012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (36417646160413822368955516269473247865877489 : Int) * 3 ≤ (4 : Int) * 28972747229607198922686561282955551012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G001082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (28972747229607198922686561282955551012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 28972747229607198922686561282955551012500000 ≤ (36417646160413822368955516269473247865877489 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G001082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 36417646160413822368955516269473247865877489 : Int) - (Nat.log2 14486373614803599461343280641477775506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G001082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G001082P01LogDown_exact : rdn (q11EdgeS005G001082P01LogArgument / pow2z q11EdgeS005G001082P01LogK) = q11EdgeS005G001082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P01LogArgument = N3.frac (36417646160413822368955516269473247865877489) (14486373614803599461343280641477775506250000) := by simp only [q11EdgeS005G001082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28972747229607198922686561282955551012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36417646160413822368955516269473247865877489 : Int) * 1 * (28972747229607198922686561282955551012500000 : Int) = (36417646160413822368955516269473247865877489 : Int) * 14486373614803599461343280641477775506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P01LogArgument / pow2z q11EdgeS005G001082P01LogK) = N3.frac (36417646160413822368955516269473247865877489) (28972747229607198922686561282955551012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28972747229607198922686561282955551012500000 : Nat) := by decide +kernel
  have hInt17 : (1382044481052 : Int) * 28972747229607198922686561282955551012500000 ≤ (36417646160413822368955516269473247865877489 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (36417646160413822368955516269473247865877489 : Int) * 1099511627776 < ((1382044481052 : Int)+1) * 28972747229607198922686561282955551012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082P01LogArgument / pow2z q11EdgeS005G001082P01LogK)) = N3.frac (1382044481052) 1099511627776 := root129_rdn_cert (1382044481052 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P01LogDown = N3.frac (345511120263) (274877906944) := by simp only [q11EdgeS005G001082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1382044481052 : Int) * 274877906944 = (345511120263 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082P01LogArgument / pow2z q11EdgeS005G001082P01LogK)) = q11EdgeS005G001082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P01LogUp_exact : rup (q11EdgeS005G001082P01LogArgument / pow2z q11EdgeS005G001082P01LogK) = q11EdgeS005G001082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P01LogArgument = N3.frac (36417646160413822368955516269473247865877489) (14486373614803599461343280641477775506250000) := by simp only [q11EdgeS005G001082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (14486373614803599461343280641477775506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28972747229607198922686561282955551012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36417646160413822368955516269473247865877489 : Int) * 1 * (28972747229607198922686561282955551012500000 : Int) = (36417646160413822368955516269473247865877489 : Int) * 14486373614803599461343280641477775506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P01LogArgument / pow2z q11EdgeS005G001082P01LogK) = N3.frac (36417646160413822368955516269473247865877489) (28972747229607198922686561282955551012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28972747229607198922686561282955551012500000 : Nat) := by decide +kernel
  have hInt17 : ((1382044481053 : Int)-1) * 28972747229607198922686561282955551012500000 < (36417646160413822368955516269473247865877489 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (36417646160413822368955516269473247865877489 : Int) * 1099511627776 ≤ (1382044481053 : Int) * 28972747229607198922686561282955551012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082P01LogArgument / pow2z q11EdgeS005G001082P01LogK)) = N3.frac (1382044481053) 1099511627776 := root129_rup_cert (1382044481053 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P01LogUp = N3.frac (1382044481053) (1099511627776) := by simp only [q11EdgeS005G001082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1382044481053 : Int) * 1099511627776 = (1382044481053 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082P01LogArgument / pow2z q11EdgeS005G001082P01LogK)) = q11EdgeS005G001082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P01LogY_exact : logCoordinate q11EdgeS005G001082P01LogDown = q11EdgeS005G001082P01LogY := by
  have hBridge1 : q11EdgeS005G001082P01LogDown = N3.frac (345511120263) (274877906944) := by simp only [q11EdgeS005G001082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((345511120263 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (70633213319 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082P01LogDown - (1 : Rat)) = N3.frac (70633213319) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((345511120263 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (620389027207 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P01LogDown + (1 : Rat)) = N3.frac (620389027207) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (70633213319 : Int) * 274877906944 * (620389027207 : Int) = (70633213319 : Int) * 274877906944 * (620389027207 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082P01LogDown - (1 : Rat)) / (q11EdgeS005G001082P01LogDown + (1 : Rat))) = N3.frac (70633213319) (620389027207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082P01LogDown = ((q11EdgeS005G001082P01LogDown - (1 : Rat)) / (q11EdgeS005G001082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082P01LogDown = N3.frac (70633213319) (620389027207) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70633213319 : Int) * 620389027207 = (70633213319 : Int) * 620389027207 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082P01LogDown = q11EdgeS005G001082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082P01LogH0 : Rat := ((29392157138542520320454465722473557323013459145332771019466877788076879323493564881704574845958988901008655959229216330412 : Rat) / 29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785)
def q11EdgeS005G001082P01LogH1 : Rat := ((25544114972787753340676753060238694454010765332532360724101325549205390300973680225973231959094307 : Rat) / 76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465)
def q11EdgeS005G001082P01LogH2 : Rat := ((39880544892151820167387321070518832037936478328586227024830373503695252832 : Rat) / 197554936420270883133226111721315295505076991498839665196534220413718469785)
def q11EdgeS005G001082P01LogH3 : Rat := ((14814746177253059303899723765581916110381095077775 : Rat) / 102657259439915309696127027681063722862575780595093)
def q11EdgeS005G001082P01LogH4 : Rat := ((4278609453281231879391188 : Rat) / 38103371962805930835864051)
def q11EdgeS005G001082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P01LogP1 : Rat := ((4989050823767358995761 : Rat) / 384882545078847786220849)
def q11EdgeS005G001082P01LogP2 : Rat := ((24890628122133763388264580950981330415969121 : Rat) / 148134573506371298262809563753338705429402280801)
def q11EdgeS005G001082P01LogP3 : Rat := ((124180608736818444147969746065373826740536199543094372088145896081 : Rat) / 57014411665301842174091229934001528284293504040069167444887220898620049)
def q11EdgeS005G001082P01LogP4 : Rat := ((619543368314356156391282659434122833730266974534438667025088915794996028052169625512641 : Rat) / 21943851867914521351645764718197456824567188027436828030018786031075941395729724167100853201601)
def q11EdgeS005G001082P01LogP5 : Rat := ((3090933352048342881699137149603141761223142479537938516693713433033422328851588400134540046704150642570914801 : Rat) / 8445805555756168961221564050215095125463436725190319525378906819152076263218992422677910838175701120782306834106379249)
def q11EdgeS005G001082P01LogP6 : Rat := ((15420823586246789302719269700642271235675663355767724280565022233471800930258036434765029101872758488362936398745611259922451158561 : Rat) / 3250643137540506780168083070144727949038936104585853541386847406403360344872665498736877715014727722777598888353424944755917679265552464762401)
theorem q11EdgeS005G001082P01LogH6_exact : hsum (q11EdgeS005G001082P01LogY ^ 2) 6 0 = q11EdgeS005G001082P01LogH6 := by
  have hBridge1 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge8 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082P01LogH5_exact : hsum (q11EdgeS005G001082P01LogY ^ 2) 5 1 = q11EdgeS005G001082P01LogH5 := by
  have hBridge1 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge8 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4989050823767358995761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 384882545078847786220849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH6)) = q11EdgeS005G001082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P01LogY ^ 2) 5 0 q11EdgeS005G001082P01LogH6 q11EdgeS005G001082P01LogH5 q11EdgeS005G001082P01LogH6_exact hBridge32
theorem q11EdgeS005G001082P01LogH4_exact : hsum (q11EdgeS005G001082P01LogY ^ 2) 4 2 = q11EdgeS005G001082P01LogH4 := by
  have hBridge1 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge8 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P01LogH4 = N3.frac (4278609453281231879391188) (38103371962805930835864051) := by simp only [q11EdgeS005G001082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4233707995867325648429339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4989050823767358995761 : Int) * (1 : Int) * (4233707995867325648429339 : Int) = (4989050823767358995761 : Int) * 384882545078847786220849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH5) = N3.frac (4989050823767358995761) (4233707995867325648429339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4233707995867325648429339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (38103371962805930835864051 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4233707995867325648429339 + (4989050823767358995761 : Int) * 9) * (38103371962805930835864051 : Int) = (4278609453281231879391188 : Int) * 9 * 4233707995867325648429339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH5)) = N3.frac (4278609453281231879391188) (38103371962805930835864051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38103371962805930835864051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38103371962805930835864051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4278609453281231879391188 : Int) * 38103371962805930835864051 = (4278609453281231879391188 : Int) * 38103371962805930835864051 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH5)) = q11EdgeS005G001082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P01LogY ^ 2) 4 1 q11EdgeS005G001082P01LogH5 q11EdgeS005G001082P01LogH4 q11EdgeS005G001082P01LogH5_exact hBridge32
theorem q11EdgeS005G001082P01LogH3_exact : hsum (q11EdgeS005G001082P01LogY ^ 2) 3 3 = q11EdgeS005G001082P01LogH3 := by
  have hBridge1 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge8 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P01LogH3 = N3.frac (14814746177253059303899723765581916110381095077775) (102657259439915309696127027681063722862575780595093) := by simp only [q11EdgeS005G001082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P01LogH4 = N3.frac (4278609453281231879391188) (38103371962805930835864051) := by simp only [q11EdgeS005G001082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38103371962805930835864051 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14665322777130758528018146811580531837510825799299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4989050823767358995761 : Int) * (4278609453281231879391188 : Int) * (14665322777130758528018146811580531837510825799299 : Int) = (21346200017471539411653850571626324695752754068 : Int) * 384882545078847786220849 * 38103371962805930835864051 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH4) = N3.frac (21346200017471539411653850571626324695752754068) (14665322777130758528018146811580531837510825799299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14665322777130758528018146811580531837510825799299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (102657259439915309696127027681063722862575780595093 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14665322777130758528018146811580531837510825799299 + (21346200017471539411653850571626324695752754068 : Int) * 7) * (102657259439915309696127027681063722862575780595093 : Int) = (14814746177253059303899723765581916110381095077775 : Int) * 7 * 14665322777130758528018146811580531837510825799299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH4)) = N3.frac (14814746177253059303899723765581916110381095077775) (102657259439915309696127027681063722862575780595093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102657259439915309696127027681063722862575780595093 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (102657259439915309696127027681063722862575780595093 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14814746177253059303899723765581916110381095077775 : Int) * 102657259439915309696127027681063722862575780595093 = (14814746177253059303899723765581916110381095077775 : Int) * 102657259439915309696127027681063722862575780595093 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH4)) = q11EdgeS005G001082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P01LogY ^ 2) 3 2 q11EdgeS005G001082P01LogH4 q11EdgeS005G001082P01LogH3 q11EdgeS005G001082P01LogH4_exact hBridge32
theorem q11EdgeS005G001082P01LogH2_exact : hsum (q11EdgeS005G001082P01LogY ^ 2) 2 4 = q11EdgeS005G001082P01LogH2 := by
  have hBridge1 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge8 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P01LogH2 = N3.frac (39880544892151820167387321070518832037936478328586227024830373503695252832) (197554936420270883133226111721315295505076991498839665196534220413718469785) := by simp only [q11EdgeS005G001082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P01LogH3 = N3.frac (14814746177253059303899723765581916110381095077775) (102657259439915309696127027681063722862575780595093) := by simp only [q11EdgeS005G001082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (102657259439915309696127027681063722862575780595093 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39510987284054176626645222344263059101015398299767933039306844082743693957 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4989050823767358995761 : Int) * (14814746177253059303899723765581916110381095077775 : Int) * (39510987284054176626645222344263059101015398299767933039306844082743693957 : Int) = (73911521619528708148419745251154587384216005763658797104705884190311775 : Int) * 384882545078847786220849 * 102657259439915309696127027681063722862575780595093 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH3) = N3.frac (73911521619528708148419745251154587384216005763658797104705884190311775) (39510987284054176626645222344263059101015398299767933039306844082743693957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39510987284054176626645222344263059101015398299767933039306844082743693957 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (197554936420270883133226111721315295505076991498839665196534220413718469785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39510987284054176626645222344263059101015398299767933039306844082743693957 + (73911521619528708148419745251154587384216005763658797104705884190311775 : Int) * 5) * (197554936420270883133226111721315295505076991498839665196534220413718469785 : Int) = (39880544892151820167387321070518832037936478328586227024830373503695252832 : Int) * 5 * 39510987284054176626645222344263059101015398299767933039306844082743693957 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH3)) = N3.frac (39880544892151820167387321070518832037936478328586227024830373503695252832) (197554936420270883133226111721315295505076991498839665196534220413718469785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197554936420270883133226111721315295505076991498839665196534220413718469785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (197554936420270883133226111721315295505076991498839665196534220413718469785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39880544892151820167387321070518832037936478328586227024830373503695252832 : Int) * 197554936420270883133226111721315295505076991498839665196534220413718469785 = (39880544892151820167387321070518832037936478328586227024830373503695252832 : Int) * 197554936420270883133226111721315295505076991498839665196534220413718469785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH3)) = q11EdgeS005G001082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P01LogY ^ 2) 2 3 q11EdgeS005G001082P01LogH3 q11EdgeS005G001082P01LogH2 q11EdgeS005G001082P01LogH3_exact hBridge32
theorem q11EdgeS005G001082P01LogH1_exact : hsum (q11EdgeS005G001082P01LogY ^ 2) 1 5 = q11EdgeS005G001082P01LogH1 := by
  have hBridge1 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge8 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P01LogH1 = N3.frac (25544114972787753340676753060238694454010765332532360724101325549205390300973680225973231959094307) (76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465) := by simp only [q11EdgeS005G001082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P01LogH2 = N3.frac (39880544892151820167387321070518832037936478328586227024830373503695252832) (197554936420270883133226111721315295505076991498839665196534220413718469785) := by simp only [q11EdgeS005G001082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (197554936420270883133226111721315295505076991498839665196534220413718469785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4989050823767358995761 : Int) * (39880544892151820167387321070518832037936478328586227024830373503695252832 : Int) * (76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 : Int) = (198966065346481179525894810720631821635663160842824349429627683312677988905848812971746511245152 : Int) * 384882545078847786220849 * 197554936420270883133226111721315295505076991498839665196534220413718469785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH2) = N3.frac (198966065346481179525894810720631821635663160842824349429627683312677988905848812971746511245152) (76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 + (198966065346481179525894810720631821635663160842824349429627683312677988905848812971746511245152 : Int) * 3) * (76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 : Int) = (25544114972787753340676753060238694454010765332532360724101325549205390300973680225973231959094307 : Int) * 3 * 76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH2)) = N3.frac (25544114972787753340676753060238694454010765332532360724101325549205390300973680225973231959094307) (76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25544114972787753340676753060238694454010765332532360724101325549205390300973680225973231959094307 : Int) * 76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 = (25544114972787753340676753060238694454010765332532360724101325549205390300973680225973231959094307 : Int) * 76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH2)) = q11EdgeS005G001082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P01LogY ^ 2) 1 4 q11EdgeS005G001082P01LogH2 q11EdgeS005G001082P01LogH1 q11EdgeS005G001082P01LogH2_exact hBridge32
theorem q11EdgeS005G001082P01LogH0_exact : hsum (q11EdgeS005G001082P01LogY ^ 2) 0 6 = q11EdgeS005G001082P01LogH0 := by
  have hBridge1 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge8 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P01LogH0 = N3.frac (29392157138542520320454465722473557323013459145332771019466877788076879323493564881704574845958988901008655959229216330412) (29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785) := by simp only [q11EdgeS005G001082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P01LogH1 = N3.frac (25544114972787753340676753060238694454010765332532360724101325549205390300973680225973231959094307) (76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465) := by simp only [q11EdgeS005G001082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4989050823767358995761 : Int) * (25544114972787753340676753060238694454010765332532360724101325549205390300973680225973231959094307 : Int) * (29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 : Int) = (127440887847394869821746288478252713282650892548313864028965659714935071439756137125613791680184517497962779050612232627 : Int) * 384882545078847786220849 * 76035446722323816483452574748554187897125306515068609124015093597678136936203494239004456343547465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH1) = N3.frac (127440887847394869821746288478252713282650892548313864028965659714935071439756137125613791680184517497962779050612232627) (29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 + (127440887847394869821746288478252713282650892548313864028965659714935071439756137125613791680184517497962779050612232627 : Int) * 1) * (29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 : Int) = (29392157138542520320454465722473557323013459145332771019466877788076879323493564881704574845958988901008655959229216330412 : Int) * 1 * 29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH1)) = N3.frac (29392157138542520320454465722473557323013459145332771019466877788076879323493564881704574845958988901008655959229216330412) (29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29392157138542520320454465722473557323013459145332771019466877788076879323493564881704574845958988901008655959229216330412 : Int) * 29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 = (29392157138542520320454465722473557323013459145332771019466877788076879323493564881704574845958988901008655959229216330412 : Int) * 29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P01LogY ^ 2) * q11EdgeS005G001082P01LogH1)) = q11EdgeS005G001082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P01LogY ^ 2) 0 5 q11EdgeS005G001082P01LogH1 q11EdgeS005G001082P01LogH0 q11EdgeS005G001082P01LogH1_exact hBridge32
theorem q11EdgeS005G001082P01LogP0_exact : (q11EdgeS005G001082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P01LogP0 := by
  have hBridge1 : q11EdgeS005G001082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082P01LogP1_exact : (q11EdgeS005G001082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P01LogP1 := by
  have hBridge1 : q11EdgeS005G001082P01LogP1 = N3.frac (4989050823767358995761) (384882545078847786220849) := by simp only [q11EdgeS005G001082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge10 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4989050823767358995761 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 1 * 384882545078847786220849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P01LogP0 * (q11EdgeS005G001082P01LogY ^ 2)) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4989050823767358995761 : Int) * 384882545078847786220849 = (4989050823767358995761 : Int) * 384882545078847786220849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P01LogP0 * (q11EdgeS005G001082P01LogY ^ 2)) = q11EdgeS005G001082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P01LogY ^ 2) 0 q11EdgeS005G001082P01LogP0 q11EdgeS005G001082P01LogP1 q11EdgeS005G001082P01LogP0_exact hBridge19
theorem q11EdgeS005G001082P01LogP2_exact : (q11EdgeS005G001082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P01LogP2 := by
  have hBridge1 : q11EdgeS005G001082P01LogP2 = N3.frac (24890628122133763388264580950981330415969121) (148134573506371298262809563753338705429402280801) := by simp only [q11EdgeS005G001082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P01LogP1 = N3.frac (4989050823767358995761) (384882545078847786220849) := by simp only [q11EdgeS005G001082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge10 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge9.trans hBridge8
  have hInt11 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (148134573506371298262809563753338705429402280801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4989050823767358995761 : Int) * (4989050823767358995761 : Int) * (148134573506371298262809563753338705429402280801 : Int) = (24890628122133763388264580950981330415969121 : Int) * 384882545078847786220849 * 384882545078847786220849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P01LogP1 * (q11EdgeS005G001082P01LogY ^ 2)) = N3.frac (24890628122133763388264580950981330415969121) (148134573506371298262809563753338705429402280801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148134573506371298262809563753338705429402280801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (148134573506371298262809563753338705429402280801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24890628122133763388264580950981330415969121 : Int) * 148134573506371298262809563753338705429402280801 = (24890628122133763388264580950981330415969121 : Int) * 148134573506371298262809563753338705429402280801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P01LogP1 * (q11EdgeS005G001082P01LogY ^ 2)) = q11EdgeS005G001082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P01LogY ^ 2) 1 q11EdgeS005G001082P01LogP1 q11EdgeS005G001082P01LogP2 q11EdgeS005G001082P01LogP1_exact hBridge19
theorem q11EdgeS005G001082P01LogP3_exact : (q11EdgeS005G001082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P01LogP3 := by
  have hBridge1 : q11EdgeS005G001082P01LogP3 = N3.frac (124180608736818444147969746065373826740536199543094372088145896081) (57014411665301842174091229934001528284293504040069167444887220898620049) := by simp only [q11EdgeS005G001082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P01LogP2 = N3.frac (24890628122133763388264580950981330415969121) (148134573506371298262809563753338705429402280801) := by simp only [q11EdgeS005G001082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge10 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge9.trans hBridge8
  have hInt11 : (148134573506371298262809563753338705429402280801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (57014411665301842174091229934001528284293504040069167444887220898620049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24890628122133763388264580950981330415969121 : Int) * (4989050823767358995761 : Int) * (57014411665301842174091229934001528284293504040069167444887220898620049 : Int) = (124180608736818444147969746065373826740536199543094372088145896081 : Int) * 148134573506371298262809563753338705429402280801 * 384882545078847786220849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P01LogP2 * (q11EdgeS005G001082P01LogY ^ 2)) = N3.frac (124180608736818444147969746065373826740536199543094372088145896081) (57014411665301842174091229934001528284293504040069167444887220898620049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57014411665301842174091229934001528284293504040069167444887220898620049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (57014411665301842174091229934001528284293504040069167444887220898620049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (124180608736818444147969746065373826740536199543094372088145896081 : Int) * 57014411665301842174091229934001528284293504040069167444887220898620049 = (124180608736818444147969746065373826740536199543094372088145896081 : Int) * 57014411665301842174091229934001528284293504040069167444887220898620049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P01LogP2 * (q11EdgeS005G001082P01LogY ^ 2)) = q11EdgeS005G001082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P01LogY ^ 2) 2 q11EdgeS005G001082P01LogP2 q11EdgeS005G001082P01LogP3 q11EdgeS005G001082P01LogP2_exact hBridge19
theorem q11EdgeS005G001082P01LogP4_exact : (q11EdgeS005G001082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P01LogP4 := by
  have hBridge1 : q11EdgeS005G001082P01LogP4 = N3.frac (619543368314356156391282659434122833730266974534438667025088915794996028052169625512641) (21943851867914521351645764718197456824567188027436828030018786031075941395729724167100853201601) := by simp only [q11EdgeS005G001082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P01LogP3 = N3.frac (124180608736818444147969746065373826740536199543094372088145896081) (57014411665301842174091229934001528284293504040069167444887220898620049) := by simp only [q11EdgeS005G001082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge10 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge9.trans hBridge8
  have hInt11 : (57014411665301842174091229934001528284293504040069167444887220898620049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21943851867914521351645764718197456824567188027436828030018786031075941395729724167100853201601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (124180608736818444147969746065373826740536199543094372088145896081 : Int) * (4989050823767358995761 : Int) * (21943851867914521351645764718197456824567188027436828030018786031075941395729724167100853201601 : Int) = (619543368314356156391282659434122833730266974534438667025088915794996028052169625512641 : Int) * 57014411665301842174091229934001528284293504040069167444887220898620049 * 384882545078847786220849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P01LogP3 * (q11EdgeS005G001082P01LogY ^ 2)) = N3.frac (619543368314356156391282659434122833730266974534438667025088915794996028052169625512641) (21943851867914521351645764718197456824567188027436828030018786031075941395729724167100853201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21943851867914521351645764718197456824567188027436828030018786031075941395729724167100853201601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21943851867914521351645764718197456824567188027436828030018786031075941395729724167100853201601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (619543368314356156391282659434122833730266974534438667025088915794996028052169625512641 : Int) * 21943851867914521351645764718197456824567188027436828030018786031075941395729724167100853201601 = (619543368314356156391282659434122833730266974534438667025088915794996028052169625512641 : Int) * 21943851867914521351645764718197456824567188027436828030018786031075941395729724167100853201601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P01LogP3 * (q11EdgeS005G001082P01LogY ^ 2)) = q11EdgeS005G001082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P01LogY ^ 2) 3 q11EdgeS005G001082P01LogP3 q11EdgeS005G001082P01LogP4 q11EdgeS005G001082P01LogP3_exact hBridge19
theorem q11EdgeS005G001082P01LogP5_exact : (q11EdgeS005G001082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P01LogP5 := by
  have hBridge1 : q11EdgeS005G001082P01LogP5 = N3.frac (3090933352048342881699137149603141761223142479537938516693713433033422328851588400134540046704150642570914801) (8445805555756168961221564050215095125463436725190319525378906819152076263218992422677910838175701120782306834106379249) := by simp only [q11EdgeS005G001082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P01LogP4 = N3.frac (619543368314356156391282659434122833730266974534438667025088915794996028052169625512641) (21943851867914521351645764718197456824567188027436828030018786031075941395729724167100853201601) := by simp only [q11EdgeS005G001082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge10 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge9.trans hBridge8
  have hInt11 : (21943851867914521351645764718197456824567188027436828030018786031075941395729724167100853201601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8445805555756168961221564050215095125463436725190319525378906819152076263218992422677910838175701120782306834106379249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (619543368314356156391282659434122833730266974534438667025088915794996028052169625512641 : Int) * (4989050823767358995761 : Int) * (8445805555756168961221564050215095125463436725190319525378906819152076263218992422677910838175701120782306834106379249 : Int) = (3090933352048342881699137149603141761223142479537938516693713433033422328851588400134540046704150642570914801 : Int) * 21943851867914521351645764718197456824567188027436828030018786031075941395729724167100853201601 * 384882545078847786220849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P01LogP4 * (q11EdgeS005G001082P01LogY ^ 2)) = N3.frac (3090933352048342881699137149603141761223142479537938516693713433033422328851588400134540046704150642570914801) (8445805555756168961221564050215095125463436725190319525378906819152076263218992422677910838175701120782306834106379249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8445805555756168961221564050215095125463436725190319525378906819152076263218992422677910838175701120782306834106379249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8445805555756168961221564050215095125463436725190319525378906819152076263218992422677910838175701120782306834106379249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3090933352048342881699137149603141761223142479537938516693713433033422328851588400134540046704150642570914801 : Int) * 8445805555756168961221564050215095125463436725190319525378906819152076263218992422677910838175701120782306834106379249 = (3090933352048342881699137149603141761223142479537938516693713433033422328851588400134540046704150642570914801 : Int) * 8445805555756168961221564050215095125463436725190319525378906819152076263218992422677910838175701120782306834106379249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P01LogP4 * (q11EdgeS005G001082P01LogY ^ 2)) = q11EdgeS005G001082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P01LogY ^ 2) 4 q11EdgeS005G001082P01LogP4 q11EdgeS005G001082P01LogP5 q11EdgeS005G001082P01LogP4_exact hBridge19
theorem q11EdgeS005G001082P01LogP6_exact : (q11EdgeS005G001082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P01LogP6 := by
  have hBridge1 : q11EdgeS005G001082P01LogP6 = N3.frac (15420823586246789302719269700642271235675663355767724280565022233471800930258036434765029101872758488362936398745611259922451158561) (3250643137540506780168083070144727949038936104585853541386847406403360344872665498736877715014727722777598888353424944755917679265552464762401) := by simp only [q11EdgeS005G001082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P01LogP5 = N3.frac (3090933352048342881699137149603141761223142479537938516693713433033422328851588400134540046704150642570914801) (8445805555756168961221564050215095125463436725190319525378906819152076263218992422677910838175701120782306834106379249) := by simp only [q11EdgeS005G001082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge10 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge9.trans hBridge8
  have hInt11 : (8445805555756168961221564050215095125463436725190319525378906819152076263218992422677910838175701120782306834106379249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3250643137540506780168083070144727949038936104585853541386847406403360344872665498736877715014727722777598888353424944755917679265552464762401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3090933352048342881699137149603141761223142479537938516693713433033422328851588400134540046704150642570914801 : Int) * (4989050823767358995761 : Int) * (3250643137540506780168083070144727949038936104585853541386847406403360344872665498736877715014727722777598888353424944755917679265552464762401 : Int) = (15420823586246789302719269700642271235675663355767724280565022233471800930258036434765029101872758488362936398745611259922451158561 : Int) * 8445805555756168961221564050215095125463436725190319525378906819152076263218992422677910838175701120782306834106379249 * 384882545078847786220849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P01LogP5 * (q11EdgeS005G001082P01LogY ^ 2)) = N3.frac (15420823586246789302719269700642271235675663355767724280565022233471800930258036434765029101872758488362936398745611259922451158561) (3250643137540506780168083070144727949038936104585853541386847406403360344872665498736877715014727722777598888353424944755917679265552464762401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3250643137540506780168083070144727949038936104585853541386847406403360344872665498736877715014727722777598888353424944755917679265552464762401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3250643137540506780168083070144727949038936104585853541386847406403360344872665498736877715014727722777598888353424944755917679265552464762401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15420823586246789302719269700642271235675663355767724280565022233471800930258036434765029101872758488362936398745611259922451158561 : Int) * 3250643137540506780168083070144727949038936104585853541386847406403360344872665498736877715014727722777598888353424944755917679265552464762401 = (15420823586246789302719269700642271235675663355767724280565022233471800930258036434765029101872758488362936398745611259922451158561 : Int) * 3250643137540506780168083070144727949038936104585853541386847406403360344872665498736877715014727722777598888353424944755917679265552464762401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P01LogP5 * (q11EdgeS005G001082P01LogY ^ 2)) = q11EdgeS005G001082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P01LogY ^ 2) 5 q11EdgeS005G001082P01LogP5 q11EdgeS005G001082P01LogP6 q11EdgeS005G001082P01LogP5_exact hBridge19
def q11EdgeS005G001082P01LogPositive : QI := ⟨((1013579279923 : Rat) / 1099511627776), ((1013579279927 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082P01LogPositive_exact : logPos q11EdgeS005G001082P01LogArgument q11EdgeS005G001082P01LogK = q11EdgeS005G001082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082P01LogArgument q11EdgeS005G001082P01LogK q11EdgeS005G001082P01LogDown q11EdgeS005G001082P01LogUp q11EdgeS005G001082P01LogY q11EdgeS005G001082P01LogH0 q11EdgeS005G001082P01LogP6 q11EdgeS005G001082P01LogPositive
    q11EdgeS005G001082P01LogDown_exact q11EdgeS005G001082P01LogUp_exact q11EdgeS005G001082P01LogY_exact q11EdgeS005G001082P01LogH0_exact q11EdgeS005G001082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P01LogDown = N3.frac (345511120263) (274877906944) := by simp only [q11EdgeS005G001082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P01LogUp = N3.frac (1382044481053) (1099511627776) := by simp only [q11EdgeS005G001082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P01LogY = N3.frac (70633213319) (620389027207) := by simp only [q11EdgeS005G001082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082P01LogH0 = N3.frac (29392157138542520320454465722473557323013459145332771019466877788076879323493564881704574845958988901008655959229216330412) (29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785) := by simp only [q11EdgeS005G001082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P01LogP6 = N3.frac (15420823586246789302719269700642271235675663355767724280565022233471800930258036434765029101872758488362936398745611259922451158561) (3250643137540506780168083070144727949038936104585853541386847406403360344872665498736877715014727722777598888353424944755917679265552464762401) := by simp only [q11EdgeS005G001082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (345511120263 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (620389027207 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 620389027207 ≤ (70633213319 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G001082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70633213319 : Int) * (29392157138542520320454465722473557323013459145332771019466877788076879323493564881704574845958988901008655959229216330412 : Int) * (18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495 : Int) = (2076062505072242474546552516401648226733184247720381038659385080460137092028141376613206235432822828170497770633717803883189183157428 : Int) * 620389027207 * 29264716250695125450632719433995304609730808252784457155437912128361944252053808744578961054278804383510693180178604097785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogH0) = N3.frac (2076062505072242474546552516401648226733184247720381038659385080460137092028141376613206235432822828170497770633717803883189183157428) (18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2076062505072242474546552516401648226733184247720381038659385080460137092028141376613206235432822828170497770633717803883189183157428 : Int) * (18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495 : Int) = (4152125010144484949093105032803296453466368495440762077318770160920274184056282753226412470865645656340995541267435607766378366314856 : Int) * 1 * 18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogH0)) = N3.frac (4152125010144484949093105032803296453466368495440762077318770160920274184056282753226412470865645656340995541267435607766378366314856) (18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3250643137540506780168083070144727949038936104585853541386847406403360344872665498736877715014727722777598888353424944755917679265552464762401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2016663333895865303906264855837053717003929840490247690154762176123131707011432979046483052874503909611968950356825903483811485096129127839367102779644007 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70633213319 : Int) * (15420823586246789302719269700642271235675663355767724280565022233471800930258036434765029101872758488362936398745611259922451158561 : Int) * (2016663333895865303906264855837053717003929840490247690154762176123131707011432979046483052874503909611968950356825903483811485096129127839367102779644007 : Int) = (1089222321922036063397817443537358815498136852904773058124325021266791537078018529210832528193821532703507265745828404137150848079997806073959 : Int) * 620389027207 * 3250643137540506780168083070144727949038936104585853541386847406403360344872665498736877715014727722777598888353424944755917679265552464762401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogP6) = N3.frac (1089222321922036063397817443537358815498136852904773058124325021266791537078018529210832528193821532703507265745828404137150848079997806073959) (2016663333895865303906264855837053717003929840490247690154762176123131707011432979046483052874503909611968950356825903483811485096129127839367102779644007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (620389027207 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (70633213319 : Int) * (70633213319 : Int) * (384882545078847786220849 : Int) = (4989050823767358995761 : Int) * 620389027207 * 620389027207 := by decide +kernel
  have hBridge36 : (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) = N3.frac (4989050823767358995761) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G001082P01LogY ^ 2) = (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogY) := pow_two q11EdgeS005G001082P01LogY
  have hBridge38 : (q11EdgeS005G001082P01LogY ^ 2) = N3.frac (4989050823767358995761) (384882545078847786220849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 384882545078847786220849 - (4989050823767358995761 : Int) * 1) * (384882545078847786220849 : Int) = (379893494255080427225088 : Int) * 1 * 384882545078847786220849 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G001082P01LogY ^ 2)) = N3.frac (379893494255080427225088) (384882545078847786220849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2016663333895865303906264855837053717003929840490247690154762176123131707011432979046483052874503909611968950356825903483811485096129127839367102779644007 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (384882545078847786220849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1990522278667773754555215206008125591870977789600716951654154397667063161919100491938032955133453084631118125886097661769477861459285237689986607726198784 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (379893494255080427225088 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1089222321922036063397817443537358815498136852904773058124325021266791537078018529210832528193821532703507265745828404137150848079997806073959 : Int) * 384882545078847786220849 * (1990522278667773754555215206008125591870977789600716951654154397667063161919100491938032955133453084631118125886097661769477861459285237689986607726198784 : Int) = (1089222321922036063397817443537358815498136852904773058124325021266791537078018529210832528193821532703507265745828404137150848079997806073959 : Int) * 2016663333895865303906264855837053717003929840490247690154762176123131707011432979046483052874503909611968950356825903483811485096129127839367102779644007 * (379893494255080427225088 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogP6) / ((1 : Rat) - (q11EdgeS005G001082P01LogY ^ 2))) = N3.frac (1089222321922036063397817443537358815498136852904773058124325021266791537078018529210832528193821532703507265745828404137150848079997806073959) (1990522278667773754555215206008125591870977789600716951654154397667063161919100491938032955133453084631118125886097661769477861459285237689986607726198784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1990522278667773754555215206008125591870977789600716951654154397667063161919100491938032955133453084631118125886097661769477861459285237689986607726198784 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (995261139333886877277607603004062795935488894800358475827077198833531580959550245969016477566726542315559062943048830884738930729642618844993303863099392 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1089222321922036063397817443537358815498136852904773058124325021266791537078018529210832528193821532703507265745828404137150848079997806073959 : Int) * (995261139333886877277607603004062795935488894800358475827077198833531580959550245969016477566726542315559062943048830884738930729642618844993303863099392 : Int) = (1089222321922036063397817443537358815498136852904773058124325021266791537078018529210832528193821532703507265745828404137150848079997806073959 : Int) * 1 * 1990522278667773754555215206008125591870977789600716951654154397667063161919100491938032955133453084631118125886097661769477861459285237689986607726198784 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogP6) / ((1 : Rat) - (q11EdgeS005G001082P01LogY ^ 2)))) = N3.frac (1089222321922036063397817443537358815498136852904773058124325021266791537078018529210832528193821532703507265745828404137150848079997806073959) (995261139333886877277607603004062795935488894800358475827077198833531580959550245969016477566726542315559062943048830884738930729642618844993303863099392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G001082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G001082P01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G001082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1382044481053 : Int) * 274877906944 - (345511120263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G001082P01LogUp - q11EdgeS005G001082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1382044481052 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (345511120263 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1382044481052 : Int) = (1 : Int) * 1099511627776 * (345511120263 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G001082P01LogUp - q11EdgeS005G001082P01LogDown) / q11EdgeS005G001082P01LogDown) = N3.frac (1) (1382044481052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (995261139333886877277607603004062795935488894800358475827077198833531580959550245969016477566726542315559062943048830884738930729642618844993303863099392 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((4152125010144484949093105032803296453466368495440762077318770160920274184056282753226412470865645656340995541267435607766378366314856 : Int) * 995261139333886877277607603004062795935488894800358475827077198833531580959550245969016477566726542315559062943048830884738930729642618844993303863099392 - (1089222321922036063397817443537358815498136852904773058124325021266791537078018529210832528193821532703507265745828404137150848079997806073959 : Int) * 18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495) * (1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760 : Int) = (262894213113358557155016693182404392047702655769087897543151794451965467507281845371757801750246959439613592046872474311473337146924825095624012307416295243 : Int) * 18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495 * 995261139333886877277607603004062795935488894800358475827077198833531580959550245969016477566726542315559062943048830884738930729642618844993303863099392 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogP6) / ((1 : Rat) - (q11EdgeS005G001082P01LogY ^ 2))))) = N3.frac (262894213113358557155016693182404392047702655769087897543151794451965467507281845371757801750246959439613592046872474311473337146924825095624012307416295243) (1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G001082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (109627400963844236684383085391015294008778540944520381887462059464714906311824849519177821310955920827338287134096279112994524478219721294972159000576000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((262894213113358557155016693182404392047702655769087897543151794451965467507281845371757801750246959439613592046872474311473337146924825095624012307416295243 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760) * (109627400963844236684383085391015294008778540944520381887462059464714906311824849519177821310955920827338287134096279112994524478219721294972159000576000000000000000000000 : Int) = (101059469788007386223799907286864207642772977523868321435180205185103010031497257714505608108569186338749056589935926402223772020599781279622129980140369482959044674271067 : Int) * 1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogP6) / ((1 : Rat) - (q11EdgeS005G001082P01LogY ^ 2))))) + ((q11EdgeS005G001082P01LogK : Rat) * L2.lo)) = N3.frac (101059469788007386223799907286864207642772977523868321435180205185103010031497257714505608108569186338749056589935926402223772020599781279622129980140369482959044674271067) (109627400963844236684383085391015294008778540944520381887462059464714906311824849519177821310955920827338287134096279112994524478219721294972159000576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (995261139333886877277607603004062795935488894800358475827077198833531580959550245969016477566726542315559062943048830884738930729642618844993303863099392 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((4152125010144484949093105032803296453466368495440762077318770160920274184056282753226412470865645656340995541267435607766378366314856 : Int) * 995261139333886877277607603004062795935488894800358475827077198833531580959550245969016477566726542315559062943048830884738930729642618844993303863099392 + (1089222321922036063397817443537358815498136852904773058124325021266791537078018529210832528193821532703507265745828404137150848079997806073959 : Int) * 18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495) * (1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760 : Int) = (262894213115874660718656596488853350342273954632888593673361820216232658306408133822408024552723982579741319787417576095346200760481643554688807239447140533 : Int) * 18155508846257633215854860312301310672236538918082796723711696695401613508930827618868571583262766576445246293533253370740020053436495 * 995261139333886877277607603004062795935488894800358475827077198833531580959550245969016477566726542315559062943048830884738930729642618844993303863099392 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogP6) / ((1 : Rat) - (q11EdgeS005G001082P01LogY ^ 2))))) = N3.frac (262894213115874660718656596488853350342273954632888593673361820216232658306408133822408024552723982579741319787417576095346200760481643554688807239447140533) (1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1382044481052 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((262894213115874660718656596488853350342273954632888593673361820216232658306408133822408024552723982579741319787417576095346200760481643554688807239447140533 : Int) * 1382044481052 + (1 : Int) * 1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760) * (1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760 : Int) = (262894213116706418763850358906479589635329767708463971911542053122350606946828626660877248110582692632779704037234261074177033181983618482133009036117727413 : Int) * 1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760 * 1382044481052 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogP6) / ((1 : Rat) - (q11EdgeS005G001082P01LogY ^ 2))))) + ((q11EdgeS005G001082P01LogUp - q11EdgeS005G001082P01LogDown) / q11EdgeS005G001082P01LogDown)) = N3.frac (262894213116706418763850358906479589635329767708463971911542053122350606946828626660877248110582692632779704037234261074177033181983618482133009036117727413) (1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G001082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (109627400963844236684383085391015294008778540944520381887462059464714906311824849519177821310955920827338287134096279112994524478219721294972159000576000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((262894213116706418763850358906479589635329767708463971911542053122350606946828626660877248110582692632779704037234261074177033181983618482133009036117727413 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760) * (109627400963844236684383085391015294008778540944520381887462059464714906311824849519177821310955920827338287134096279112994524478219721294972159000576000000000000000000000 : Int) = (101059469788326663187032252137404925428692429115440679270730107943117646403026556063292169629750675684991992344898023181005488057659375890425817094254574785652027087177893 : Int) * 1149526615930639343255636781469692529305489673494414039580274164652728976008280534094214031589569156374470717699221399671873464992737224765967265961879797760 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogP6) / ((1 : Rat) - (q11EdgeS005G001082P01LogY ^ 2))))) + ((q11EdgeS005G001082P01LogUp - q11EdgeS005G001082P01LogDown) / q11EdgeS005G001082P01LogDown)) + ((q11EdgeS005G001082P01LogK : Rat) * L2.hi)) = N3.frac (101059469788326663187032252137404925428692429115440679270730107943117646403026556063292169629750675684991992344898023181005488057659375890425817094254574785652027087177893) (109627400963844236684383085391015294008778540944520381887462059464714906311824849519177821310955920827338287134096279112994524478219721294972159000576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (109627400963844236684383085391015294008778540944520381887462059464714906311824849519177821310955920827338287134096279112994524478219721294972159000576000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1013579279923 : Int) * 109627400963844236684383085391015294008778540944520381887462059464714906311824849519177821310955920827338287134096279112994524478219721294972159000576000000000000000000000 ≤ (101059469788007386223799907286864207642772977523868321435180205185103010031497257714505608108569186338749056589935926402223772020599781279622129980140369482959044674271067 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (101059469788007386223799907286864207642772977523868321435180205185103010031497257714505608108569186338749056589935926402223772020599781279622129980140369482959044674271067 : Int) * 1099511627776 < ((1013579279923 : Int)+1) * 109627400963844236684383085391015294008778540944520381887462059464714906311824849519177821310955920827338287134096279112994524478219721294972159000576000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogP6) / ((1 : Rat) - (q11EdgeS005G001082P01LogY ^ 2))))) + ((q11EdgeS005G001082P01LogK : Rat) * L2.lo))) = N3.frac (1013579279923) 1099511627776 := root129_rdn_cert (1013579279923 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (109627400963844236684383085391015294008778540944520381887462059464714906311824849519177821310955920827338287134096279112994524478219721294972159000576000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1013579279927 : Int)-1) * 109627400963844236684383085391015294008778540944520381887462059464714906311824849519177821310955920827338287134096279112994524478219721294972159000576000000000000000000000 < (101059469788326663187032252137404925428692429115440679270730107943117646403026556063292169629750675684991992344898023181005488057659375890425817094254574785652027087177893 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (101059469788326663187032252137404925428692429115440679270730107943117646403026556063292169629750675684991992344898023181005488057659375890425817094254574785652027087177893 : Int) * 1099511627776 ≤ (1013579279927 : Int) * 109627400963844236684383085391015294008778540944520381887462059464714906311824849519177821310955920827338287134096279112994524478219721294972159000576000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogP6) / ((1 : Rat) - (q11EdgeS005G001082P01LogY ^ 2))))) + ((q11EdgeS005G001082P01LogUp - q11EdgeS005G001082P01LogDown) / q11EdgeS005G001082P01LogDown)) + ((q11EdgeS005G001082P01LogK : Rat) * L2.hi))) = N3.frac (1013579279927) 1099511627776 := root129_rup_cert (1013579279927 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G001082P01LogPositive.lo = N3.frac (1013579279923) (1099511627776) := by simp only [q11EdgeS005G001082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G001082P01LogPositive.hi = N3.frac (1013579279927) (1099511627776) := by simp only [q11EdgeS005G001082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1013579279923 : Int) * 1099511627776 = (1013579279923 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogP6) / ((1 : Rat) - (q11EdgeS005G001082P01LogY ^ 2))))) + ((q11EdgeS005G001082P01LogK : Rat) * L2.lo))) = q11EdgeS005G001082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1013579279927 : Int) * 1099511627776 = (1013579279927 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P01LogY * q11EdgeS005G001082P01LogP6) / ((1 : Rat) - (q11EdgeS005G001082P01LogY ^ 2))))) + ((q11EdgeS005G001082P01LogUp - q11EdgeS005G001082P01LogDown) / q11EdgeS005G001082P01LogDown)) + ((q11EdgeS005G001082P01LogK : Rat) * L2.hi))) = q11EdgeS005G001082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G001082P01LogValue : QI := ⟨((1013579279923 : Rat) / 1099511627776), ((1013579279927 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082P01LogValue_exact : logI q11EdgeS005G001082P01LogArgument = q11EdgeS005G001082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082P01LogArgument q11EdgeS005G001082P01LogK q11EdgeS005G001082P01LogPositive q11EdgeS005G001082P01LogValue q11EdgeS005G001082P01LogK_exact q11EdgeS005G001082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P01LogArgument = N3.frac (36417646160413822368955516269473247865877489) (14486373614803599461343280641477775506250000) := by simp only [q11EdgeS005G001082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (14486373614803599461343280641477775506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 14486373614803599461343280641477775506250000 < (36417646160413822368955516269473247865877489 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P01LogPositive.lo = N3.frac (1013579279923) (1099511627776) := by simp only [q11EdgeS005G001082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082P01LogPositive.hi = N3.frac (1013579279927) (1099511627776) := by simp only [q11EdgeS005G001082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082P01LogValue.lo = N3.frac (1013579279923) (1099511627776) := by simp only [q11EdgeS005G001082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082P01LogValue.hi = N3.frac (1013579279927) (1099511627776) := by simp only [q11EdgeS005G001082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1013579279923 : Int) * 1099511627776 = (1013579279923 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P01LogPositive.lo = q11EdgeS005G001082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1013579279927 : Int) * 1099511627776 = (1013579279927 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082P01LogPositive.hi = q11EdgeS005G001082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082P01AtanMagnitude : Rat := ((4392537907939648934183 : Rat) / 4138025723425000000000)
def q11EdgeS005G001082P01AtanReduced : Rat := ((4138025723425000000000 : Rat) / 4392537907939648934183)
def q11EdgeS005G001082P01AtanRatio : Rat := ((3374489169881053197451 : Rat) / 29984228802033595736732)
def q11EdgeS005G001082P01AtanDown : Rat := ((61870693833 : Rat) / 549755813888)
def q11EdgeS005G001082P01AtanUp : Rat := ((123741387667 : Rat) / 1099511627776)
def q11EdgeS005G001082P01AtanIndex : Nat := 3
theorem q11EdgeS005G001082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082P01AtanArgument = q11EdgeS005G001082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082P01AtanArgument = N3.frac (4392537907939648934183) (4138025723425000000000) := by simp only [q11EdgeS005G001082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4138025723425000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4138025723425000000000 ≤ (4392537907939648934183 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P01AtanMagnitude = N3.frac (4392537907939648934183) (4138025723425000000000) := by simp only [q11EdgeS005G001082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4392537907939648934183 : Int) * 4138025723425000000000 = (4392537907939648934183 : Int) * 4138025723425000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P01AtanArgument = q11EdgeS005G001082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082P01AtanMagnitude = q11EdgeS005G001082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G001082P01AtanMagnitude = N3.frac (4392537907939648934183) (4138025723425000000000) := by simp only [q11EdgeS005G001082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4138025723425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4138025723425000000000 < (4392537907939648934183 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G001082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4138025723425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4392537907939648934183 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4392537907939648934183 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4138025723425000000000 * (4392537907939648934183 : Int) = (4138025723425000000000 : Int) * 1 * (4392537907939648934183 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G001082P01AtanMagnitude) = N3.frac (4138025723425000000000) (4392537907939648934183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G001082P01AtanReduced = N3.frac (4138025723425000000000) (4392537907939648934183) := by simp only [q11EdgeS005G001082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4392537907939648934183 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4392537907939648934183 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4138025723425000000000 : Int) * 4392537907939648934183 = (4138025723425000000000 : Int) * 4392537907939648934183 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G001082P01AtanMagnitude) = q11EdgeS005G001082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G001082P01AtanIndex_exact : atIdx q11EdgeS005G001082P01AtanReduced = q11EdgeS005G001082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G001082P01AtanReduced = N3.frac (4138025723425000000000) (4392537907939648934183) := by simp only [q11EdgeS005G001082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4392537907939648934183 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4392537907939648934183 ≤ (4138025723425000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4392537907939648934183 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4392537907939648934183 ≤ (4138025723425000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (4392537907939648934183 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 4392537907939648934183 ≤ (4138025723425000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G001082P01AtanIndex]
theorem q11EdgeS005G001082P01AtanRatio_exact : (q11EdgeS005G001082P01AtanReduced - (q11EdgeS005G001082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082P01AtanReduced * ((q11EdgeS005G001082P01AtanIndex : Rat) / 4)) = q11EdgeS005G001082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G001082P01AtanReduced = N3.frac (4138025723425000000000) (4392537907939648934183) := by simp only [q11EdgeS005G001082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G001082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G001082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G001082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4392537907939648934183 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17570151631758595736732 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4138025723425000000000 : Int) * 4 - (3 : Int) * 4392537907939648934183) * (17570151631758595736732 : Int) = (3374489169881053197451 : Int) * 4392537907939648934183 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082P01AtanReduced - ((q11EdgeS005G001082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3374489169881053197451) (17570151631758595736732) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4392537907939648934183 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4392537907939648934183 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4138025723425000000000 : Int) * (3 : Int) * (4392537907939648934183 : Int) = (3103519292568750000000 : Int) * 4392537907939648934183 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P01AtanReduced * ((q11EdgeS005G001082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3103519292568750000000) (4392537907939648934183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4392537907939648934183 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4392537907939648934183 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4392537907939648934183 + (3103519292568750000000 : Int) * 1) * (4392537907939648934183 : Int) = (7496057200508398934183 : Int) * 1 * 4392537907939648934183 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082P01AtanReduced * ((q11EdgeS005G001082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7496057200508398934183) (4392537907939648934183) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17570151631758595736732 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4392537907939648934183 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29984228802033595736732 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7496057200508398934183 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3374489169881053197451 : Int) * 4392537907939648934183 * (29984228802033595736732 : Int) = (3374489169881053197451 : Int) * 17570151631758595736732 * (7496057200508398934183 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082P01AtanReduced - ((q11EdgeS005G001082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P01AtanReduced * ((q11EdgeS005G001082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3374489169881053197451) (29984228802033595736732) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082P01AtanRatio = N3.frac (3374489169881053197451) (29984228802033595736732) := by simp only [q11EdgeS005G001082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (29984228802033595736732 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (29984228802033595736732 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3374489169881053197451 : Int) * 29984228802033595736732 = (3374489169881053197451 : Int) * 29984228802033595736732 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082P01AtanReduced - ((q11EdgeS005G001082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P01AtanReduced * ((q11EdgeS005G001082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082P01AtanDown_exact : rdn q11EdgeS005G001082P01AtanRatio = q11EdgeS005G001082P01AtanDown := by
  have hBridge1 : q11EdgeS005G001082P01AtanRatio = N3.frac (3374489169881053197451) (29984228802033595736732) := by simp only [q11EdgeS005G001082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (29984228802033595736732 : Nat) := by decide +kernel
  have hInt3 : (123741387666 : Int) * 29984228802033595736732 ≤ (3374489169881053197451 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3374489169881053197451 : Int) * 1099511627776 < ((123741387666 : Int)+1) * 29984228802033595736732 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082P01AtanRatio) = N3.frac (123741387666) 1099511627776 := root129_rdn_cert (123741387666 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (123741387666 : Int) * 549755813888 = (61870693833 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082P01AtanRatio) = q11EdgeS005G001082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082P01AtanUp_exact : rup q11EdgeS005G001082P01AtanRatio = q11EdgeS005G001082P01AtanUp := by
  have hBridge1 : q11EdgeS005G001082P01AtanRatio = N3.frac (3374489169881053197451) (29984228802033595736732) := by simp only [q11EdgeS005G001082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (29984228802033595736732 : Nat) := by decide +kernel
  have hInt3 : ((123741387667 : Int)-1) * 29984228802033595736732 < (3374489169881053197451 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3374489169881053197451 : Int) * 1099511627776 ≤ (123741387667 : Int) * 29984228802033595736732 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082P01AtanRatio) = N3.frac (123741387667) 1099511627776 := root129_rup_cert (123741387667 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P01AtanUp = N3.frac (123741387667) (1099511627776) := by simp only [q11EdgeS005G001082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (123741387667 : Int) * 1099511627776 = (123741387667 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082P01AtanRatio) = q11EdgeS005G001082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082P01AtanH0 : Rat := ((966797395735241540273311345891125000693793913653794599344777086132790807422679621517402917394950438482662125973429066413 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G001082P01AtanH1 : Rat := ((3188131089308921796028919470306642611895373746504798116298552472147726525982041611690331699132329 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G001082P01AtanH2 : Rat := ((2106693914919671803661171888234607613147152597389574812604676731395082893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G001082P01AtanH3 : Rat := ((994986712783515000438442250025632558646205115495 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G001082P01AtanH4 : Rat := ((3290094159141838812354983 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G001082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P01AtanP1 : Rat := ((3827982755376824231889 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G001082P01AtanP2 : Rat := ((14653451975462343347816422650128734844508321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G001082P01AtanP3 : Rat := ((56093161468812309272506180018169107745260001536753552910694048369 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G001082P01AtanP4 : Rat := ((214723654797181252711591102211197384793944352964182179986798989415931881585532238239041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G001082P01AtanP5 : Rat := ((821958447735095934276614343511262072430099555556466167012109709438201842310619437493215204867628578796978449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G001082P01AtanP6 : Rat := ((3146442763566249905393945383928269388397093363267767464729671489249051621994729943033872104218248324603212062004763110718511560161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G001082P01AtanH6_exact : hsum (-q11EdgeS005G001082P01AtanDown ^ 2) 6 0 = q11EdgeS005G001082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge8 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (-3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082P01AtanH5_exact : hsum (-q11EdgeS005G001082P01AtanDown ^ 2) 5 1 = q11EdgeS005G001082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge8 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (-3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3827982755376824231889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH6)) = q11EdgeS005G001082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P01AtanDown ^ 2) 5 0 q11EdgeS005G001082P01AtanH6 q11EdgeS005G001082P01AtanH5 q11EdgeS005G001082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bea1802aa4873b51 : q11EdgeS005G001082P01AtanH4 = N3.frac (3290094159141838812354983) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanH4_exact : hsum (-q11EdgeS005G001082P01AtanDown ^ 2) 4 2 = q11EdgeS005G001082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge8 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (-3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P01AtanH4 = N3.frac (3290094159141838812354983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bea1802aa4873b51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3827982755376824231889 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3827982755376824231889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH5) = N3.frac (-3827982755376824231889) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3827982755376824231889 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3290094159141838812354983 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH5)) = N3.frac (3290094159141838812354983) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3290094159141838812354983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3290094159141838812354983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH5)) = q11EdgeS005G001082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P01AtanDown ^ 2) 4 1 q11EdgeS005G001082P01AtanH5 q11EdgeS005G001082P01AtanH4 q11EdgeS005G001082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8996f9a19957443 : q11EdgeS005G001082P01AtanH3 = N3.frac (994986712783515000438442250025632558646205115495) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanH3_exact : hsum (-q11EdgeS005G001082P01AtanDown ^ 2) 3 3 = q11EdgeS005G001082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge8 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (-3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P01AtanH3 = N3.frac (994986712783515000438442250025632558646205115495) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8996f9a19957443
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P01AtanH4 = N3.frac (3290094159141838812354983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bea1802aa4873b51
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3827982755376824231889 : Int) * (3290094159141838812354983 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1399380411640107975227296066687431052464072543 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH4) = N3.frac (-1399380411640107975227296066687431052464072543) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1399380411640107975227296066687431052464072543 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (994986712783515000438442250025632558646205115495 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH4)) = N3.frac (994986712783515000438442250025632558646205115495) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (994986712783515000438442250025632558646205115495 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (994986712783515000438442250025632558646205115495 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH4)) = q11EdgeS005G001082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P01AtanDown ^ 2) 3 2 q11EdgeS005G001082P01AtanH4 q11EdgeS005G001082P01AtanH3 q11EdgeS005G001082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_28b4482427508758 : q11EdgeS005G001082P01AtanH2 = N3.frac (2106693914919671803661171888234607613147152597389574812604676731395082893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanH2_exact : hsum (-q11EdgeS005G001082P01AtanDown ^ 2) 2 4 = q11EdgeS005G001082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge8 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (-3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P01AtanH2 = N3.frac (2106693914919671803661171888234607613147152597389574812604676731395082893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_28b4482427508758
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P01AtanH3 = N3.frac (994986712783515000438442250025632558646205115495) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8996f9a19957443
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3827982755376824231889 : Int) * (994986712783515000438442250025632558646205115495 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3808791978364368573746583469343245241557793207780849277076145907020055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH3) = N3.frac (-3808791978364368573746583469343245241557793207780849277076145907020055) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3808791978364368573746583469343245241557793207780849277076145907020055 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2106693914919671803661171888234607613147152597389574812604676731395082893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH3)) = N3.frac (2106693914919671803661171888234607613147152597389574812604676731395082893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2106693914919671803661171888234607613147152597389574812604676731395082893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2106693914919671803661171888234607613147152597389574812604676731395082893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH3)) = q11EdgeS005G001082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P01AtanDown ^ 2) 2 3 q11EdgeS005G001082P01AtanH3 q11EdgeS005G001082P01AtanH2 q11EdgeS005G001082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8b29b60304320f02 : q11EdgeS005G001082P01AtanH1 = N3.frac (3188131089308921796028919470306642611895373746504798116298552472147726525982041611690331699132329) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanH1_exact : hsum (-q11EdgeS005G001082P01AtanDown ^ 2) 1 5 = q11EdgeS005G001082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge8 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (-3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P01AtanH1 = N3.frac (3188131089308921796028919470306642611895373746504798116298552472147726525982041611690331699132329) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8b29b60304320f02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P01AtanH2 = N3.frac (2106693914919671803661171888234607613147152597389574812604676731395082893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_28b4482427508758
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3827982755376824231889 : Int) * (2106693914919671803661171888234607613147152597389574812604676731395082893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-8064387977169794190989547495803457652116617190212237834871856955386202830916613497546208974877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH2) = N3.frac (-8064387977169794190989547495803457652116617190212237834871856955386202830916613497546208974877) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-8064387977169794190989547495803457652116617190212237834871856955386202830916613497546208974877 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3188131089308921796028919470306642611895373746504798116298552472147726525982041611690331699132329 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH2)) = N3.frac (3188131089308921796028919470306642611895373746504798116298552472147726525982041611690331699132329) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3188131089308921796028919470306642611895373746504798116298552472147726525982041611690331699132329 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3188131089308921796028919470306642611895373746504798116298552472147726525982041611690331699132329 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH2)) = q11EdgeS005G001082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P01AtanDown ^ 2) 1 4 q11EdgeS005G001082P01AtanH2 q11EdgeS005G001082P01AtanH1 q11EdgeS005G001082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a16dfdb7da5f5cc2 : q11EdgeS005G001082P01AtanH0 = N3.frac (966797395735241540273311345891125000693793913653794599344777086132790807422679621517402917394950438482662125973429066413) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanH0_exact : hsum (-q11EdgeS005G001082P01AtanDown ^ 2) 0 6 = q11EdgeS005G001082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge8 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (-3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P01AtanH0 = N3.frac (966797395735241540273311345891125000693793913653794599344777086132790807422679621517402917394950438482662125973429066413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a16dfdb7da5f5cc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P01AtanH1 = N3.frac (3188131089308921796028919470306642611895373746504798116298552472147726525982041611690331699132329) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8b29b60304320f02
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3827982755376824231889 : Int) * (3188131089308921796028919470306642611895373746504798116298552472147726525982041611690331699132329 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4068036943918427517244202176413643463370861970474006553468863347823777027011647947844603125413882906813187707730879827 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH1) = N3.frac (-4068036943918427517244202176413643463370861970474006553468863347823777027011647947844603125413882906813187707730879827) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4068036943918427517244202176413643463370861970474006553468863347823777027011647947844603125413882906813187707730879827 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966797395735241540273311345891125000693793913653794599344777086132790807422679621517402917394950438482662125973429066413 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH1)) = N3.frac (966797395735241540273311345891125000693793913653794599344777086132790807422679621517402917394950438482662125973429066413) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966797395735241540273311345891125000693793913653794599344777086132790807422679621517402917394950438482662125973429066413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966797395735241540273311345891125000693793913653794599344777086132790807422679621517402917394950438482662125973429066413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P01AtanDown ^ 2)) * q11EdgeS005G001082P01AtanH1)) = q11EdgeS005G001082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P01AtanDown ^ 2) 0 5 q11EdgeS005G001082P01AtanH1 q11EdgeS005G001082P01AtanH0 q11EdgeS005G001082P01AtanH1_exact hBridge33
theorem q11EdgeS005G001082P01AtanP0_exact : (q11EdgeS005G001082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G001082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a64c7cd7d04e57ac : q11EdgeS005G001082P01AtanP1 = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanP1_exact : (q11EdgeS005G001082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G001082P01AtanP1 = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a64c7cd7d04e57ac
  have hBridge2 : q11EdgeS005G001082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge10 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3827982755376824231889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P01AtanP0 * (q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3827982755376824231889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3827982755376824231889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P01AtanP0 * (q11EdgeS005G001082P01AtanDown ^ 2)) = q11EdgeS005G001082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P01AtanDown ^ 2) 0 q11EdgeS005G001082P01AtanP0 q11EdgeS005G001082P01AtanP1 q11EdgeS005G001082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6e3333f6c0677735 : q11EdgeS005G001082P01AtanP2 = N3.frac (14653451975462343347816422650128734844508321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanP2_exact : (q11EdgeS005G001082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G001082P01AtanP2 = N3.frac (14653451975462343347816422650128734844508321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6e3333f6c0677735
  have hBridge2 : q11EdgeS005G001082P01AtanP1 = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a64c7cd7d04e57ac
  have hBridge3 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge10 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3827982755376824231889 : Int) * (3827982755376824231889 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14653451975462343347816422650128734844508321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P01AtanP1 * (q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (14653451975462343347816422650128734844508321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14653451975462343347816422650128734844508321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14653451975462343347816422650128734844508321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P01AtanP1 * (q11EdgeS005G001082P01AtanDown ^ 2)) = q11EdgeS005G001082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P01AtanDown ^ 2) 1 q11EdgeS005G001082P01AtanP1 q11EdgeS005G001082P01AtanP2 q11EdgeS005G001082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f0c80554ab17f8d1 : q11EdgeS005G001082P01AtanP3 = N3.frac (56093161468812309272506180018169107745260001536753552910694048369) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanP3_exact : (q11EdgeS005G001082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G001082P01AtanP3 = N3.frac (56093161468812309272506180018169107745260001536753552910694048369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f0c80554ab17f8d1
  have hBridge2 : q11EdgeS005G001082P01AtanP2 = N3.frac (14653451975462343347816422650128734844508321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6e3333f6c0677735
  have hBridge3 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge10 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14653451975462343347816422650128734844508321 : Int) * (3827982755376824231889 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (56093161468812309272506180018169107745260001536753552910694048369 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P01AtanP2 * (q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (56093161468812309272506180018169107745260001536753552910694048369) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56093161468812309272506180018169107745260001536753552910694048369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (56093161468812309272506180018169107745260001536753552910694048369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P01AtanP2 * (q11EdgeS005G001082P01AtanDown ^ 2)) = q11EdgeS005G001082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P01AtanDown ^ 2) 2 q11EdgeS005G001082P01AtanP2 q11EdgeS005G001082P01AtanP3 q11EdgeS005G001082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c99f69ab97c1e4e : q11EdgeS005G001082P01AtanP4 = N3.frac (214723654797181252711591102211197384793944352964182179986798989415931881585532238239041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanP4_exact : (q11EdgeS005G001082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G001082P01AtanP4 = N3.frac (214723654797181252711591102211197384793944352964182179986798989415931881585532238239041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7c99f69ab97c1e4e
  have hBridge2 : q11EdgeS005G001082P01AtanP3 = N3.frac (56093161468812309272506180018169107745260001536753552910694048369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f0c80554ab17f8d1
  have hBridge3 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge10 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56093161468812309272506180018169107745260001536753552910694048369 : Int) * (3827982755376824231889 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (214723654797181252711591102211197384793944352964182179986798989415931881585532238239041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P01AtanP3 * (q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (214723654797181252711591102211197384793944352964182179986798989415931881585532238239041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214723654797181252711591102211197384793944352964182179986798989415931881585532238239041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (214723654797181252711591102211197384793944352964182179986798989415931881585532238239041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P01AtanP3 * (q11EdgeS005G001082P01AtanDown ^ 2)) = q11EdgeS005G001082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P01AtanDown ^ 2) 3 q11EdgeS005G001082P01AtanP3 q11EdgeS005G001082P01AtanP4 q11EdgeS005G001082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d5fd4ad2c6e47cab : q11EdgeS005G001082P01AtanP5 = N3.frac (821958447735095934276614343511262072430099555556466167012109709438201842310619437493215204867628578796978449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanP5_exact : (q11EdgeS005G001082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G001082P01AtanP5 = N3.frac (821958447735095934276614343511262072430099555556466167012109709438201842310619437493215204867628578796978449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5fd4ad2c6e47cab
  have hBridge2 : q11EdgeS005G001082P01AtanP4 = N3.frac (214723654797181252711591102211197384793944352964182179986798989415931881585532238239041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7c99f69ab97c1e4e
  have hBridge3 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge10 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214723654797181252711591102211197384793944352964182179986798989415931881585532238239041 : Int) * (3827982755376824231889 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (821958447735095934276614343511262072430099555556466167012109709438201842310619437493215204867628578796978449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P01AtanP4 * (q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (821958447735095934276614343511262072430099555556466167012109709438201842310619437493215204867628578796978449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (821958447735095934276614343511262072430099555556466167012109709438201842310619437493215204867628578796978449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (821958447735095934276614343511262072430099555556466167012109709438201842310619437493215204867628578796978449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P01AtanP4 * (q11EdgeS005G001082P01AtanDown ^ 2)) = q11EdgeS005G001082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P01AtanDown ^ 2) 4 q11EdgeS005G001082P01AtanP4 q11EdgeS005G001082P01AtanP5 q11EdgeS005G001082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a373303769a75ede : q11EdgeS005G001082P01AtanP6 = N3.frac (3146442763566249905393945383928269388397093363267767464729671489249051621994729943033872104218248324603212062004763110718511560161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanP6_exact : (q11EdgeS005G001082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G001082P01AtanP6 = N3.frac (3146442763566249905393945383928269388397093363267767464729671489249051621994729943033872104218248324603212062004763110718511560161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a373303769a75ede
  have hBridge2 : q11EdgeS005G001082P01AtanP5 = N3.frac (821958447735095934276614343511262072430099555556466167012109709438201842310619437493215204867628578796978449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5fd4ad2c6e47cab
  have hBridge3 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61870693833 : Int) * (61870693833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3827982755376824231889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P01AtanDown ^ 2) = (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanDown) := pow_two q11EdgeS005G001082P01AtanDown
  have hBridge10 : (q11EdgeS005G001082P01AtanDown ^ 2) = N3.frac (3827982755376824231889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (821958447735095934276614343511262072430099555556466167012109709438201842310619437493215204867628578796978449 : Int) * (3827982755376824231889 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3146442763566249905393945383928269388397093363267767464729671489249051621994729943033872104218248324603212062004763110718511560161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P01AtanP5 * (q11EdgeS005G001082P01AtanDown ^ 2)) = N3.frac (3146442763566249905393945383928269388397093363267767464729671489249051621994729943033872104218248324603212062004763110718511560161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3146442763566249905393945383928269388397093363267767464729671489249051621994729943033872104218248324603212062004763110718511560161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3146442763566249905393945383928269388397093363267767464729671489249051621994729943033872104218248324603212062004763110718511560161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P01AtanP5 * (q11EdgeS005G001082P01AtanDown ^ 2)) = q11EdgeS005G001082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P01AtanDown ^ 2) 5 q11EdgeS005G001082P01AtanP5 q11EdgeS005G001082P01AtanP6 q11EdgeS005G001082P01AtanP5_exact hBridge19
def q11EdgeS005G001082P01AtanSeries : QI := ⟨((18078405357398040524793257966470189476280674472597435744001837316474080505067708959089214049157842788062807379341604134902442169119229943813541394923403891 : Rat) / (385 * 2 ^ 507)), ((18078405357556284168572211498110373969367644605262674506868778282757942400309306883163041340424070363214704903671626336568642577508614902833944245742060941 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS005G001082P01AtanShifted : QI := ⟨((11623697251551855901115002047442431633056352103175765751790811173201126934751309867053391506005105555947340684470474169619300749226625010072980283793890796625505085116931 : Rat) / (36716461181640625 * 2 ^ 507)), ((11623697251566947191011038788775182560451335406334039720400447202092963494816325137543427971149553830294316494948669623122966301764847429746874887258135475329735205760509 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS005G001082P01AtanPositive : QI := ⟨((12541397085268340237596575715124179811979379585498649413346654751316467797527155319321520475218684675780691878863860732122748942062497254463594960309029221668258375356931 : Rat) / (36716461181640625 * 2 ^ 507)), ((12541397085283431527569532340736716787955605444399026999729936238443569246749340217296726100007651975007432031721540627795792630183551133325633401894011563722435485937149 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS005G001082P01AtanValue : QI := ⟨((28010905545 : Rat) / 34359738368), ((448174488721 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fae3dd7e5ff33556 : q11EdgeS005G001082P01AtanSeries.lo = N3.frac (18078405357398040524793257966470189476280674472597435744001837316474080505067708959089214049157842788062807379341604134902442169119229943813541394923403891) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1508b6623c0e4650 : q11EdgeS005G001082P01AtanSeries.hi = N3.frac (18078405357556284168572211498110373969367644605262674506868778282757942400309306883163041340424070363214704903671626336568642577508614902833944245742060941) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanSeries_exact : atser q11EdgeS005G001082P01AtanRatio = q11EdgeS005G001082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082P01AtanRatio q11EdgeS005G001082P01AtanDown q11EdgeS005G001082P01AtanUp q11EdgeS005G001082P01AtanH0 q11EdgeS005G001082P01AtanP6 q11EdgeS005G001082P01AtanSeries
    q11EdgeS005G001082P01AtanDown_exact q11EdgeS005G001082P01AtanUp_exact q11EdgeS005G001082P01AtanH0_exact q11EdgeS005G001082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P01AtanDown = N3.frac (61870693833) (549755813888) := by simp only [q11EdgeS005G001082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P01AtanUp = N3.frac (123741387667) (1099511627776) := by simp only [q11EdgeS005G001082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P01AtanH0 = N3.frac (966797395735241540273311345891125000693793913653794599344777086132790807422679621517402917394950438482662125973429066413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a16dfdb7da5f5cc2
  have hBridge7 : q11EdgeS005G001082P01AtanP6 = N3.frac (3146442763566249905393945383928269388397093363267767464729671489249051621994729943033872104218248324603212062004763110718511560161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a373303769a75ede
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (61870693833 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G001082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (61870693833 : Int) * (966797395735241540273311345891125000693793913653794599344777086132790807422679621517402917394950438482662125973429066413 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (59816425670076869266553385422714957469857635814872764014729605503755770027885474683351554783443968519569889474886906861181746531029 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanH0) = N3.frac (59816425670076869266553385422714957469857635814872764014729605503755770027885474683351554783443968519569889474886906861181746531029) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61870693833 : Int) * (3146442763566249905393945383928269388397093363267767464729671489249051621994729943033872104218248324603212062004763110718511560161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (194672596887665855108594010100949594163062726105856289207728130821997223990047985044966232108566709903090534696669310610957709384192391187113 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanP6) = N3.frac (194672596887665855108594010100949594163062726105856289207728130821997223990047985044966232108566709903090534696669310610957709384192391187113) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (194672596887665855108594010100949594163062726105856289207728130821997223990047985044966232108566709903090534696669310610957709384192391187113 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (14974815145205065777584154623149968781774055854296637631363702370922863383849845003458940931428208454083887284359177739304439183399414706701 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanP6) / (13 : Rat)) = N3.frac (14974815145205065777584154623149968781774055854296637631363702370922863383849845003458940931428208454083887284359177739304439183399414706701) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((59816425670076869266553385422714957469857635814872764014729605503755770027885474683351554783443968519569889474886906861181746531029 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (14974815145205065777584154623149968781774055854296637631363702370922863383849845003458940931428208454083887284359177739304439183399414706701 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (18078405357398040524793257966470189476280674472597435744001837316474080505067708959089214049157842788062807379341604134902442169119229943813541394923403891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanH0) - ((q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanP6) / (13 : Rat))) = N3.frac (18078405357398040524793257966470189476280674472597435744001837316474080505067708959089214049157842788062807379341604134902442169119229943813541394923403891) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((59816425670076869266553385422714957469857635814872764014729605503755770027885474683351554783443968519569889474886906861181746531029 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (14974815145205065777584154623149968781774055854296637631363702370922863383849845003458940931428208454083887284359177739304439183399414706701 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (18078405357409571132455065867118929275340499948559401767009645727450230555893319563894778429810506172580007099851248728111398735978494361984758944247563661 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanH0) + ((q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanP6) / (13 : Rat))) = N3.frac (18078405357409571132455065867118929275340499948559401767009645727450230555893319563894778429810506172580007099851248728111398735978494361984758944247563661) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((123741387667 : Int) * 549755813888 - (61870693833 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G001082P01AtanUp - q11EdgeS005G001082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((18078405357409571132455065867118929275340499948559401767009645727450230555893319563894778429810506172580007099851248728111398735978494361984758944247563661 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (18078405357556284168572211498110373969367644605262674506868778282757942400309306883163041340424070363214704903671626336568642577508614902833944245742060941 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanH0) + ((q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P01AtanUp - q11EdgeS005G001082P01AtanDown)) = N3.frac (18078405357556284168572211498110373969367644605262674506868778282757942400309306883163041340424070363214704903671626336568642577508614902833944245742060941) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G001082P01AtanSeries.lo = N3.frac (18078405357398040524793257966470189476280674472597435744001837316474080505067708959089214049157842788062807379341604134902442169119229943813541394923403891) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fae3dd7e5ff33556
  have hBridge52 : q11EdgeS005G001082P01AtanSeries.hi = N3.frac (18078405357556284168572211498110373969367644605262674506868778282757942400309306883163041340424070363214704903671626336568642577508614902833944245742060941) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1508b6623c0e4650
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (18078405357398040524793257966470189476280674472597435744001837316474080505067708959089214049157842788062807379341604134902442169119229943813541394923403891 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (18078405357398040524793257966470189476280674472597435744001837316474080505067708959089214049157842788062807379341604134902442169119229943813541394923403891 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanH0) - ((q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanP6) / (13 : Rat))) = q11EdgeS005G001082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (18078405357556284168572211498110373969367644605262674506868778282757942400309306883163041340424070363214704903671626336568642577508614902833944245742060941 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (18078405357556284168572211498110373969367644605262674506868778282757942400309306883163041340424070363214704903671626336568642577508614902833944245742060941 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanH0) + ((q11EdgeS005G001082P01AtanDown * q11EdgeS005G001082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P01AtanUp - q11EdgeS005G001082P01AtanDown)) = q11EdgeS005G001082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7a8b85d1b48260a3 : q11EdgeS005G001082P01AtanShifted.lo = N3.frac (11623697251551855901115002047442431633056352103175765751790811173201126934751309867053391506005105555947340684470474169619300749226625010072980283793890796625505085116931) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6525efe10c557428 : q11EdgeS005G001082P01AtanShifted.hi = N3.frac (11623697251566947191011038788775182560451335406334039720400447202092963494816325137543427971149553830294316494948669623122966301764847429746874887258135475329735205760509) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanShifted_exact : atanS q11EdgeS005G001082P01AtanReduced = q11EdgeS005G001082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082P01AtanReduced q11EdgeS005G001082P01AtanRatio q11EdgeS005G001082P01AtanIndex q11EdgeS005G001082P01AtanSeries q11EdgeS005G001082P01AtanShifted
    q11EdgeS005G001082P01AtanIndex_exact q11EdgeS005G001082P01AtanRatio_exact q11EdgeS005G001082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P01AtanSeries.lo = N3.frac (18078405357398040524793257966470189476280674472597435744001837316474080505067708959089214049157842788062807379341604134902442169119229943813541394923403891) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fae3dd7e5ff33556
  have hBridge9 : q11EdgeS005G001082P01AtanSeries.hi = N3.frac (18078405357556284168572211498110373969367644605262674506868778282757942400309306883163041340424070363214704903671626336568642577508614902833944245742060941) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1508b6623c0e4650
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((643501108793284386802 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (18078405357398040524793257966470189476280674472597435744001837316474080505067708959089214049157842788062807379341604134902442169119229943813541394923403891 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (11623697251551855901115002047442431633056352103175765751790811173201126934751309867053391506005105555947340684470474169619300749226625010072980283793890796625505085116931 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G001082P01AtanSeries.lo) = N3.frac (11623697251551855901115002047442431633056352103175765751790811173201126934751309867053391506005105555947340684470474169619300749226625010072980283793890796625505085116931) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((643501108793284386803 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (18078405357556284168572211498110373969367644605262674506868778282757942400309306883163041340424070363214704903671626336568642577508614902833944245742060941 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (11623697251566947191011038788775182560451335406334039720400447202092963494816325137543427971149553830294316494948669623122966301764847429746874887258135475329735205760509 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G001082P01AtanSeries.hi) = N3.frac (11623697251566947191011038788775182560451335406334039720400447202092963494816325137543427971149553830294316494948669623122966301764847429746874887258135475329735205760509) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082P01AtanShifted.lo = N3.frac (11623697251551855901115002047442431633056352103175765751790811173201126934751309867053391506005105555947340684470474169619300749226625010072980283793890796625505085116931) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a8b85d1b48260a3
  have hBridge21 : q11EdgeS005G001082P01AtanShifted.hi = N3.frac (11623697251566947191011038788775182560451335406334039720400447202092963494816325137543427971149553830294316494948669623122966301764847429746874887258135475329735205760509) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6525efe10c557428
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (11623697251551855901115002047442431633056352103175765751790811173201126934751309867053391506005105555947340684470474169619300749226625010072980283793890796625505085116931 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (11623697251551855901115002047442431633056352103175765751790811173201126934751309867053391506005105555947340684470474169619300749226625010072980283793890796625505085116931 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G001082P01AtanSeries.lo) = q11EdgeS005G001082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (11623697251566947191011038788775182560451335406334039720400447202092963494816325137543427971149553830294316494948669623122966301764847429746874887258135475329735205760509 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (11623697251566947191011038788775182560451335406334039720400447202092963494816325137543427971149553830294316494948669623122966301764847429746874887258135475329735205760509 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G001082P01AtanSeries.hi) = q11EdgeS005G001082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_29f38463a77658a2 : q11EdgeS005G001082P01AtanPositive.lo = N3.frac (12541397085268340237596575715124179811979379585498649413346654751316467797527155319321520475218684675780691878863860732122748942062497254463594960309029221668258375356931) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d13d069bf00f70a8 : q11EdgeS005G001082P01AtanPositive.hi = N3.frac (12541397085283431527569532340736716787955605444399026999729936238443569246749340217296726100007651975007432031721540627795792630183551133325633401894011563722435485937149) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P01AtanPositive_exact : atanP q11EdgeS005G001082P01AtanMagnitude = q11EdgeS005G001082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082P01AtanMagnitude q11EdgeS005G001082P01AtanReduced q11EdgeS005G001082P01AtanShifted q11EdgeS005G001082P01AtanPositive
    q11EdgeS005G001082P01AtanReduced_exact q11EdgeS005G001082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P01AtanMagnitude = N3.frac (4392537907939648934183) (4138025723425000000000) := by simp only [q11EdgeS005G001082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4138025723425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4138025723425000000000 < (4392537907939648934183 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G001082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G001082P01AtanShifted.lo = N3.frac (11623697251551855901115002047442431633056352103175765751790811173201126934751309867053391506005105555947340684470474169619300749226625010072980283793890796625505085116931) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a8b85d1b48260a3
  have hBridge24 : q11EdgeS005G001082P01AtanShifted.hi = N3.frac (11623697251566947191011038788775182560451335406334039720400447202092963494816325137543427971149553830294316494948669623122966301764847429746874887258135475329735205760509) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6525efe10c557428
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (11623697251566947191011038788775182560451335406334039720400447202092963494816325137543427971149553830294316494948669623122966301764847429746874887258135475329735205760509 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (12541397085268340237596575715124179811979379585498649413346654751316467797527155319321520475218684675780691878863860732122748942062497254463594960309029221668258375356931 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082P01AtanShifted.hi) = N3.frac (12541397085268340237596575715124179811979379585498649413346654751316467797527155319321520475218684675780691878863860732122748942062497254463594960309029221668258375356931) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (11623697251551855901115002047442431633056352103175765751790811173201126934751309867053391506005105555947340684470474169619300749226625010072980283793890796625505085116931 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (12541397085283431527569532340736716787955605444399026999729936238443569246749340217296726100007651975007432031721540627795792630183551133325633401894011563722435485937149 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082P01AtanShifted.lo) = N3.frac (12541397085283431527569532340736716787955605444399026999729936238443569246749340217296726100007651975007432031721540627795792630183551133325633401894011563722435485937149) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G001082P01AtanPositive.lo = N3.frac (12541397085268340237596575715124179811979379585498649413346654751316467797527155319321520475218684675780691878863860732122748942062497254463594960309029221668258375356931) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29f38463a77658a2
  have hBridge46 : q11EdgeS005G001082P01AtanPositive.hi = N3.frac (12541397085283431527569532340736716787955605444399026999729936238443569246749340217296726100007651975007432031721540627795792630183551133325633401894011563722435485937149) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d13d069bf00f70a8
  have hInt47 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (12541397085268340237596575715124179811979379585498649413346654751316467797527155319321520475218684675780691878863860732122748942062497254463594960309029221668258375356931 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (12541397085268340237596575715124179811979379585498649413346654751316467797527155319321520475218684675780691878863860732122748942062497254463594960309029221668258375356931 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082P01AtanShifted.hi) = q11EdgeS005G001082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (12541397085283431527569532340736716787955605444399026999729936238443569246749340217296726100007651975007432031721540627795792630183551133325633401894011563722435485937149 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (12541397085283431527569532340736716787955605444399026999729936238443569246749340217296726100007651975007432031721540627795792630183551133325633401894011563722435485937149 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082P01AtanShifted.lo) = q11EdgeS005G001082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G001082P01AtanValue_exact : atanI q11EdgeS005G001082P01AtanArgument = q11EdgeS005G001082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082P01AtanArgument q11EdgeS005G001082P01AtanMagnitude q11EdgeS005G001082P01AtanPositive q11EdgeS005G001082P01AtanValue
    q11EdgeS005G001082P01AtanMagnitude_exact q11EdgeS005G001082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P01AtanArgument = N3.frac (4392537907939648934183) (4138025723425000000000) := by simp only [q11EdgeS005G001082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4138025723425000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4138025723425000000000 ≤ (4392537907939648934183 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P01AtanPositive.lo = N3.frac (12541397085268340237596575715124179811979379585498649413346654751316467797527155319321520475218684675780691878863860732122748942062497254463594960309029221668258375356931) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29f38463a77658a2
  have hBridge10 : q11EdgeS005G001082P01AtanPositive.hi = N3.frac (12541397085283431527569532340736716787955605444399026999729936238443569246749340217296726100007651975007432031721540627795792630183551133325633401894011563722435485937149) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d13d069bf00f70a8
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (896348977440 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) ≤ (12541397085268340237596575715124179811979379585498649413346654751316467797527155319321520475218684675780691878863860732122748942062497254463594960309029221668258375356931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10703542842624037730462577860022098542222112405540017192834984416019762389444593610021822855113909248175950444886406894899110534808314959483953626497096559644408813715456 rfl
  have hInt13 : (12541397085268340237596575715124179811979379585498649413346654751316467797527155319321520475218684675780691878863860732122748942062497254463594960309029221668258375356931 : Int) * 1099511627776 < ((896348977440 : Int)+1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4680434013333171985785933288398625012506979241512960638598941081014069539459211365931045620782979185699676671679884942729657089339217710505444360830903440355591186284543 rfl
  have hBridge14 : (rdn q11EdgeS005G001082P01AtanPositive.lo) = N3.frac (896348977440) 1099511627776 := root129_rdn_cert (896348977440 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((896348977442 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (12541397085283431527569532340736716787955605444399026999729936238443569246749340217296726100007651975007432031721540627795792630183551133325633401894011563722435485937149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11912614790071994460898810240210075784070878183794919904926363157959056724503611634097486038044552389027003482538239667612768194859387730084779987374190993900253818650623 rfl
  have hInt17 : (12541397085283431527569532340736716787955605444399026999729936238443569246749340217296726100007651975007432031721540627795792630183551133325633401894011563722435485937149 : Int) * 1099511627776 ≤ (896348977442 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3471362065885215255349700908210647770658213463258057926507562339074775204400193341855382437852336044848623634028052170015999429288144939904617999953809006099746181349376 rfl
  have hBridge18 : (rup q11EdgeS005G001082P01AtanPositive.hi) = N3.frac (896348977442) 1099511627776 := root129_rup_cert (896348977442 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082P01AtanValue.lo = N3.frac (28010905545) (34359738368) := by simp only [q11EdgeS005G001082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082P01AtanValue.hi = N3.frac (448174488721) (549755813888) := by simp only [q11EdgeS005G001082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (896348977440 : Int) * 34359738368 = (28010905545 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082P01AtanPositive.lo) = q11EdgeS005G001082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (896348977442 : Int) * 549755813888 = (448174488721 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082P01AtanPositive.hi) = q11EdgeS005G001082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082P01 : EV := ⟨⟨((290471145221 : Rat) / 1099511627776), ((290471145227 : Rat) / 1099511627776)⟩, ⟨((1013579279923 : Rat) / 2199023255552), ((1013579279927 : Rat) / 2199023255552)⟩, ⟨((28010905545 : Rat) / 34359738368), ((448174488721 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G001082P01AtU_exact : edge q11EdgeS005G001082P01U q11EdgeS005G001082Y = q11EdgeS005G001082P01 := by
  refine q11Edge082_exact q11EdgeS005G001082P01U q11EdgeS005G001082Y q11EdgeS005G001082P01LogArgument q11EdgeS005G001082P01AtanArgument q11EdgeS005G001082P01LogValue q11EdgeS005G001082P01AtanValue q11EdgeS005G001082P01
    q11EdgeS005G001082P01LogArgument_exact q11EdgeS005G001082P01AtanArgument_exact q11EdgeS005G001082P01LogValue_exact q11EdgeS005G001082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P01U = N3.frac (4392537907939648934183) (3806096900343395022500) := by simp only [q11EdgeS005G001082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 3806096900343395022500 ≤ (4392537907939648934183 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082P01LogValue.lo = N3.frac (1013579279923) (1099511627776) := by simp only [q11EdgeS005G001082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082P01LogValue.hi = N3.frac (1013579279927) (1099511627776) := by simp only [q11EdgeS005G001082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1013579279923 : Int) * (2199023255552 : Int) = (1013579279923 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.lo) = N3.frac (1013579279923) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1013579279927 : Int) * (2199023255552 : Int) = (1013579279927 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.hi) = N3.frac (1013579279927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082P01AtanValue.lo = N3.frac (28010905545) (34359738368) := by simp only [q11EdgeS005G001082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082P01AtanValue.hi = N3.frac (448174488721) (549755813888) := by simp only [q11EdgeS005G001082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1013579279923 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1185443975629 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1185443975629) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4392537907939648934183 : Int) * (-1185443975629 : Int) * (8369695596739508629118302289920000 : Int) = (-5207107600689067836736448077026107 : Int) * 3806096900343395022500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.lo) - (1 : Rat))) = N3.frac (-5207107600689067836736448077026107) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (408676542809546319781167104 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (28010905545 : Int) * (408676542809546319781167104 : Int) = (362218274005118652786328125 : Int) * 1522438760137358009 * 34359738368 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082P01AtanValue.lo) = N3.frac (362218274005118652786328125) (408676542809546319781167104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (408676542809546319781167104 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5207107600689067836736448077026107 : Int) * 408676542809546319781167104 + (362218274005118652786328125 : Int) * 8369695596739508629118302289920000) * (8369695596739508629118302289920000 : Int) = (2211122650935762172327551922973893 : Int) * 8369695596739508629118302289920000 * 408676542809546319781167104 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P01AtanValue.lo)) = N3.frac (2211122650935762172327551922973893) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1013579279927 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1185443975625 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1185443975625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3806096900343395022500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (13391512954783213806589283663872 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4392537907939648934183 : Int) * (-1185443975625 : Int) * (13391512954783213806589283663872 : Int) = (-8331372161074396296167503170063 : Int) * 3806096900343395022500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.hi) - (1 : Rat))) = N3.frac (-8331372161074396296167503170063) (13391512954783213806589283663872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6538824684952741116498673664 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (448174488721 : Int) * (6538824684952741116498673664 : Int) = (5795492384094829774966953125 : Int) * 1522438760137358009 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082P01AtanValue.hi) = N3.frac (5795492384094829774966953125) (6538824684952741116498673664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13391512954783213806589283663872 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6538824684952741116498673664 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (13391512954783213806589283663872 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-8331372161074396296167503170063 : Int) * 6538824684952741116498673664 + (5795492384094829774966953125 : Int) * 13391512954783213806589283663872) * (13391512954783213806589283663872 : Int) = (3537796241551815082964816829937 : Int) * 13391512954783213806589283663872 * 6538824684952741116498673664 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P01AtanValue.hi)) = N3.frac (3537796241551815082964816829937) (13391512954783213806589283663872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8369695596739508629118302289920000 : Nat) := by decide +kernel
  have hInt79 : (290471145221 : Int) * 8369695596739508629118302289920000 ≤ (2211122650935762172327551922973893 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2211122650935762172327551922973893 : Int) * 1099511627776 < ((290471145221 : Int)+1) * 8369695596739508629118302289920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P01AtanValue.lo))) = N3.frac (290471145221) 1099511627776 := root129_rdn_cert (290471145221 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13391512954783213806589283663872 : Nat) := by decide +kernel
  have hInt83 : ((290471145227 : Int)-1) * 13391512954783213806589283663872 < (3537796241551815082964816829937 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3537796241551815082964816829937 : Int) * 1099511627776 ≤ (290471145227 : Int) * 13391512954783213806589283663872 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P01AtanValue.hi))) = N3.frac (290471145227) 1099511627776 := root129_rup_cert (290471145227 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082P01.g.lo = N3.frac (290471145221) (1099511627776) := by simp only [q11EdgeS005G001082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (290471145221 : Int) * 1099511627776 = (290471145221 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P01AtanValue.lo))) = q11EdgeS005G001082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082P01.g.hi = N3.frac (290471145227) (1099511627776) := by simp only [q11EdgeS005G001082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (290471145227 : Int) * 1099511627776 = (290471145227 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P01AtanValue.hi))) = q11EdgeS005G001082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082P01.l.lo = N3.frac (1013579279923) (2199023255552) := by simp only [q11EdgeS005G001082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1013579279923 : Int) * 2199023255552 = (1013579279923 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.lo) = q11EdgeS005G001082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082P01.l.hi = N3.frac (1013579279927) (2199023255552) := by simp only [q11EdgeS005G001082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1013579279927 : Int) * 2199023255552 = (1013579279927 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P01LogValue.hi) = q11EdgeS005G001082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082P01.a.lo = N3.frac (28010905545) (34359738368) := by simp only [q11EdgeS005G001082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (28010905545 : Int) * 34359738368 = (28010905545 : Int) * 34359738368 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082P01AtanValue.lo = q11EdgeS005G001082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082P01.a.hi = N3.frac (448174488721) (549755813888) := by simp only [q11EdgeS005G001082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (448174488721 : Int) * 549755813888 = (448174488721 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082P01AtanValue.hi = q11EdgeS005G001082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082P01_exact : edge (q11EdgeS005G001082X - pinnedEdge 1) q11EdgeS005G001082Y = q11EdgeS005G001082P01 := by
  rw [q11EdgeS005G001082P01U_exact]
  exact q11EdgeS005G001082P01AtU_exact

end Li2Lean.P0.Q11Data
end
