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

def q11EdgeS005G001082P06U : Rat := ((4027454690450054090241 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082P06LogArgument : Rat := ((84713418834536119388114646044722654171438081 : Rat) / 57945494459214397845373122565911102025000000)
def q11EdgeS005G001082P06AtanArgument : Rat := ((4027454690450054090241 : Rat) / 8276051446850000000000)
theorem q11EdgeS005G001082P06U_exact : q11EdgeS005G001082X - pinnedEdge 6 = q11EdgeS005G001082P06U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 32 - (32 : Int) * 7612193800686790045000) * (7612193800686790045000 : Int) = (4027454690450054090241 : Int) * 7612193800686790045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X - pinnedEdge 6) = N3.frac (4027454690450054090241) (7612193800686790045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082P06U = N3.frac (4027454690450054090241) (7612193800686790045000) := by simp only [q11EdgeS005G001082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4027454690450054090241 : Int) * 7612193800686790045000 = (4027454690450054090241 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X - pinnedEdge 6) = q11EdgeS005G001082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082P06LogArgument_exact : q11EdgeS005G001082P06U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082P06LogArgument := by
  have hBridge1 : q11EdgeS005G001082P06U = N3.frac (4027454690450054090241) (7612193800686790045000) := by simp only [q11EdgeS005G001082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4027454690450054090241 : Int) * (4027454690450054090241 : Int) * (57945494459214397845373122565911102025000000 : Int) = (16220391283628141013192146044722654171438081 : Int) * 7612193800686790045000 * 7612193800686790045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P06U * q11EdgeS005G001082P06U) = N3.frac (16220391283628141013192146044722654171438081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06U ^ 2) = (q11EdgeS005G001082P06U * q11EdgeS005G001082P06U) := pow_two q11EdgeS005G001082P06U
  have hBridge8 : (q11EdgeS005G001082P06U ^ 2) = N3.frac (16220391283628141013192146044722654171438081) (57945494459214397845373122565911102025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2317819778368575913814924902636444081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1655210289370000000 : Int) * (1655210289370000000 : Int) * (2317819778368575913814924902636444081 : Int) = (2739721102036319134996900000000000000 : Int) * 1522438760137358009 * 1522438760137358009 := by decide +kernel
  have hBridge14 : (q11EdgeS005G001082Y * q11EdgeS005G001082Y) = N3.frac (2739721102036319134996900000000000000) (2317819778368575913814924902636444081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G001082Y ^ 2) = (q11EdgeS005G001082Y * q11EdgeS005G001082Y) := pow_two q11EdgeS005G001082Y
  have hBridge16 : (q11EdgeS005G001082Y ^ 2) = N3.frac (2739721102036319134996900000000000000) (2317819778368575913814924902636444081) := hBridge15.trans hBridge14
  have hInt17 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2317819778368575913814924902636444081 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((16220391283628141013192146044722654171438081 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 57945494459214397845373122565911102025000000) * (57945494459214397845373122565911102025000000 : Int) = (84713418834536119388114646044722654171438081 : Int) * 57945494459214397845373122565911102025000000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082P06U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (84713418834536119388114646044722654171438081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082P06LogArgument = N3.frac (84713418834536119388114646044722654171438081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (84713418834536119388114646044722654171438081 : Int) * 57945494459214397845373122565911102025000000 = (84713418834536119388114646044722654171438081 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082P06U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082P06AtanArgument_exact : q11EdgeS005G001082P06U / q11EdgeS005G001082Y = q11EdgeS005G001082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G001082P06U = N3.frac (4027454690450054090241) (7612193800686790045000) := by simp only [q11EdgeS005G001082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4027454690450054090241 : Int) * 1522438760137358009 * (8276051446850000000000 : Int) = (4027454690450054090241 : Int) * 7612193800686790045000 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P06U / q11EdgeS005G001082Y) = N3.frac (4027454690450054090241) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082P06AtanArgument = N3.frac (4027454690450054090241) (8276051446850000000000) := by simp only [q11EdgeS005G001082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4027454690450054090241 : Int) * 8276051446850000000000 = (4027454690450054090241 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P06U / q11EdgeS005G001082Y) = q11EdgeS005G001082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082P06LogK : Int := 1
def q11EdgeS005G001082P06LogDown : Rat := ((803715542567 : Rat) / 1099511627776)
def q11EdgeS005G001082P06LogUp : Rat := ((100464442821 : Rat) / 137438953472)
def q11EdgeS005G001082P06LogY : Rat := ((-295796085209 : Rat) / 1903227170343)
theorem q11EdgeS005G001082P06LogK_exact : logRed q11EdgeS005G001082P06LogArgument = q11EdgeS005G001082P06LogK := by
  have hBridge1 : q11EdgeS005G001082P06LogArgument = N3.frac (84713418834536119388114646044722654171438081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57945494459214397845373122565911102025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (18056225658729433394260804230953930794696321 : Int) * 84713418834536119388114646044722654171438081 + (-26397300102003169754292674609759621852815050 : Int) * 57945494459214397845373122565911102025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082P06LogArgument.num = (84713418834536119388114646044722654171438081 : Int) ∧ q11EdgeS005G001082P06LogArgument.den = (57945494459214397845373122565911102025000000 : Nat) := N3.canonical hInt2 (18056225658729433394260804230953930794696321) (-26397300102003169754292674609759621852815050) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 84713418834536119388114646044722654171438081 := by decide +kernel
  have hInt6 : (84713418834536119388114646044722654171438081 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 84713418834536119388114646044722654171438081 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 57945494459214397845373122565911102025000000 := by decide +kernel
  have hInt9 : (57945494459214397845373122565911102025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 57945494459214397845373122565911102025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84713418834536119388114646044722654171438081 : Int) * 1 * (57945494459214397845373122565911102025000000 : Int) = (84713418834536119388114646044722654171438081 : Int) * 57945494459214397845373122565911102025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P06LogArgument / pow2z (0 : Int)) = N3.frac (84713418834536119388114646044722654171438081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 57945494459214397845373122565911102025000000 < (84713418834536119388114646044722654171438081 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G001082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 145 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 84713418834536119388114646044722654171438081 : Int) - (Nat.log2 57945494459214397845373122565911102025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G001082P06LogArgument (0) he hBridge42
theorem q11EdgeS005G001082P06LogDown_exact : rdn (q11EdgeS005G001082P06LogArgument / pow2z q11EdgeS005G001082P06LogK) = q11EdgeS005G001082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P06LogArgument = N3.frac (84713418834536119388114646044722654171438081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115890988918428795690746245131822204050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (84713418834536119388114646044722654171438081 : Int) * 1 * (115890988918428795690746245131822204050000000 : Int) = (84713418834536119388114646044722654171438081 : Int) * 57945494459214397845373122565911102025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P06LogArgument / pow2z q11EdgeS005G001082P06LogK) = N3.frac (84713418834536119388114646044722654171438081) (115890988918428795690746245131822204050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (115890988918428795690746245131822204050000000 : Nat) := by decide +kernel
  have hInt17 : (803715542567 : Int) * 115890988918428795690746245131822204050000000 ≤ (84713418834536119388114646044722654171438081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (84713418834536119388114646044722654171438081 : Int) * 1099511627776 < ((803715542567 : Int)+1) * 115890988918428795690746245131822204050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082P06LogArgument / pow2z q11EdgeS005G001082P06LogK)) = N3.frac (803715542567) 1099511627776 := root129_rdn_cert (803715542567 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P06LogDown = N3.frac (803715542567) (1099511627776) := by simp only [q11EdgeS005G001082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (803715542567 : Int) * 1099511627776 = (803715542567 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082P06LogArgument / pow2z q11EdgeS005G001082P06LogK)) = q11EdgeS005G001082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P06LogUp_exact : rup (q11EdgeS005G001082P06LogArgument / pow2z q11EdgeS005G001082P06LogK) = q11EdgeS005G001082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P06LogArgument = N3.frac (84713418834536119388114646044722654171438081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115890988918428795690746245131822204050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (84713418834536119388114646044722654171438081 : Int) * 1 * (115890988918428795690746245131822204050000000 : Int) = (84713418834536119388114646044722654171438081 : Int) * 57945494459214397845373122565911102025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P06LogArgument / pow2z q11EdgeS005G001082P06LogK) = N3.frac (84713418834536119388114646044722654171438081) (115890988918428795690746245131822204050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (115890988918428795690746245131822204050000000 : Nat) := by decide +kernel
  have hInt17 : ((803715542568 : Int)-1) * 115890988918428795690746245131822204050000000 < (84713418834536119388114646044722654171438081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (84713418834536119388114646044722654171438081 : Int) * 1099511627776 ≤ (803715542568 : Int) * 115890988918428795690746245131822204050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082P06LogArgument / pow2z q11EdgeS005G001082P06LogK)) = N3.frac (803715542568) 1099511627776 := root129_rup_cert (803715542568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P06LogUp = N3.frac (100464442821) (137438953472) := by simp only [q11EdgeS005G001082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (803715542568 : Int) * 137438953472 = (100464442821 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082P06LogArgument / pow2z q11EdgeS005G001082P06LogK)) = q11EdgeS005G001082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P06LogY_exact : logCoordinate q11EdgeS005G001082P06LogDown = q11EdgeS005G001082P06LogY := by
  have hBridge1 : q11EdgeS005G001082P06LogDown = N3.frac (803715542567) (1099511627776) := by simp only [q11EdgeS005G001082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((803715542567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-295796085209 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082P06LogDown - (1 : Rat)) = N3.frac (-295796085209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((803715542567 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1903227170343 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P06LogDown + (1 : Rat)) = N3.frac (1903227170343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-295796085209 : Int) * 1099511627776 * (1903227170343 : Int) = (-295796085209 : Int) * 1099511627776 * (1903227170343 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082P06LogDown - (1 : Rat)) / (q11EdgeS005G001082P06LogDown + (1 : Rat))) = N3.frac (-295796085209) (1903227170343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082P06LogDown = ((q11EdgeS005G001082P06LogDown - (1 : Rat)) / (q11EdgeS005G001082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082P06LogDown = N3.frac (-295796085209) (1903227170343) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-295796085209 : Int) * 1903227170343 = (-295796085209 : Int) * 1903227170343 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082P06LogDown = q11EdgeS005G001082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082P06LogH0 : Rat := ((80682562664956285194161851097616406637924287708790385891717931393884435240309622956673899312457652229808286572405115197446596 : Rat) / 80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955)
def q11EdgeS005G001082P06LogH1 : Rat := ((7473109393608544814432420787337859353269299522243522315043060719004453547756784302824817950541707161 : Rat) / 22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795)
def q11EdgeS005G001082P06LogH2 : Rat := ((1241319296286747886561651845343250762733964874244348784013689598762083690016 : Rat) / 6099345698497448570978878524713913926246195967309182505791709654462740540955)
def q11EdgeS005G001082P06LogH3 : Rat := ((49031549574321448773131556204530230238107426939165 : Rat) / 336768906369407739108133414725499112234264617878159)
def q11EdgeS005G001082P06LogH4 : Rat := ((1504906229536102963825084 : Rat) / 13281670093750016708704713)
def q11EdgeS005G001082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P06LogP1 : Rat := ((87495324024969988573681 : Rat) / 3622273661931822738737649)
def q11EdgeS005G001082P06LogP2 : Rat := ((7655431726234490481684534264657759700765889761 : Rat) / 13120866481924976848368834339954510866270050047201)
def q11EdgeS005G001082P06LogP3 : Rat := ((669814479437922087400574631927038208530012958105113665036569271980241 : Rat) / 47527369079200897955679572919848679944775552992019603941234101203605770449)
def q11EdgeS005G001082P06LogP4 : Rat := ((58605634915037590821920596852390833190084663854676473890637655073654174647443450526004637121 : Rat) / 172157137236502318812782898202320142934532552936282258049055618008036200635185261800125262327934401)
def q11EdgeS005G001082P06LogP5 : Rat := ((5127719016580308515325177829939263705263678050338848348995147539015805652322834932856313906637257822064590776212401 : Rat) / 623600263925364612313919166654353471413904239466034163935430887411576031549501269720988749381375629145096748055148420963249)
def q11EdgeS005G001082P06LogP6 : Rat := ((448651436864694550821392477402928254105198814552742165534392035158660062478357229327741193536551854701984185335543189839694839509494418081 : Rat) / 2258850811590581610814639652834080024777789866510178419673510069134543025291094636278286669543833280023754772725796103211813149409072458130881661601)
theorem q11EdgeS005G001082P06LogH6_exact : hsum (q11EdgeS005G001082P06LogY ^ 2) 6 0 = q11EdgeS005G001082P06LogH6 := by
  have hBridge1 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge8 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082P06LogH5_exact : hsum (q11EdgeS005G001082P06LogY ^ 2) 5 1 = q11EdgeS005G001082P06LogH5 := by
  have hBridge1 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge8 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (87495324024969988573681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3622273661931822738737649 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH6)) = q11EdgeS005G001082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P06LogY ^ 2) 5 0 q11EdgeS005G001082P06LogH6 q11EdgeS005G001082P06LogH5 q11EdgeS005G001082P06LogH6_exact hBridge32
theorem q11EdgeS005G001082P06LogH4_exact : hsum (q11EdgeS005G001082P06LogY ^ 2) 4 2 = q11EdgeS005G001082P06LogH4 := by
  have hBridge1 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge8 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P06LogH4 = N3.frac (1504906229536102963825084) (13281670093750016708704713) := by simp only [q11EdgeS005G001082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39845010281250050126114139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (87495324024969988573681 : Int) * (1 : Int) * (39845010281250050126114139 : Int) = (87495324024969988573681 : Int) * 3622273661931822738737649 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH5) = N3.frac (87495324024969988573681) (39845010281250050126114139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39845010281250050126114139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13281670093750016708704713 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39845010281250050126114139 + (87495324024969988573681 : Int) * 9) * (13281670093750016708704713 : Int) = (1504906229536102963825084 : Int) * 9 * 39845010281250050126114139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH5)) = N3.frac (1504906229536102963825084) (13281670093750016708704713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13281670093750016708704713 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13281670093750016708704713 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1504906229536102963825084 : Int) * 13281670093750016708704713 = (1504906229536102963825084 : Int) * 13281670093750016708704713 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH5)) = q11EdgeS005G001082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P06LogY ^ 2) 4 1 q11EdgeS005G001082P06LogH5 q11EdgeS005G001082P06LogH4 q11EdgeS005G001082P06LogH5_exact hBridge32
theorem q11EdgeS005G001082P06LogH3_exact : hsum (q11EdgeS005G001082P06LogY ^ 2) 3 3 = q11EdgeS005G001082P06LogH3 := by
  have hBridge1 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge8 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P06LogH3 = N3.frac (49031549574321448773131556204530230238107426939165) (336768906369407739108133414725499112234264617878159) := by simp only [q11EdgeS005G001082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P06LogH4 = N3.frac (1504906229536102963825084) (13281670093750016708704713) := by simp only [q11EdgeS005G001082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13281670093750016708704713 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48109843767058248444019059246499873176323516839737 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (87495324024969988573681 : Int) * (1504906229536102963825084 : Int) * (48109843767058248444019059246499873176323516839737 : Int) = (131672258180457189873213851147193865969130014204 : Int) * 3622273661931822738737649 * 13281670093750016708704713 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH4) = N3.frac (131672258180457189873213851147193865969130014204) (48109843767058248444019059246499873176323516839737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48109843767058248444019059246499873176323516839737 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (336768906369407739108133414725499112234264617878159 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48109843767058248444019059246499873176323516839737 + (131672258180457189873213851147193865969130014204 : Int) * 7) * (336768906369407739108133414725499112234264617878159 : Int) = (49031549574321448773131556204530230238107426939165 : Int) * 7 * 48109843767058248444019059246499873176323516839737 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH4)) = N3.frac (49031549574321448773131556204530230238107426939165) (336768906369407739108133414725499112234264617878159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336768906369407739108133414725499112234264617878159 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (336768906369407739108133414725499112234264617878159 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49031549574321448773131556204530230238107426939165 : Int) * 336768906369407739108133414725499112234264617878159 = (49031549574321448773131556204530230238107426939165 : Int) * 336768906369407739108133414725499112234264617878159 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH4)) = q11EdgeS005G001082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P06LogY ^ 2) 3 2 q11EdgeS005G001082P06LogH4 q11EdgeS005G001082P06LogH3 q11EdgeS005G001082P06LogH4_exact hBridge32
theorem q11EdgeS005G001082P06LogH2_exact : hsum (q11EdgeS005G001082P06LogY ^ 2) 2 4 = q11EdgeS005G001082P06LogH2 := by
  have hBridge1 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge8 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P06LogH2 = N3.frac (1241319296286747886561651845343250762733964874244348784013689598762083690016) (6099345698497448570978878524713913926246195967309182505791709654462740540955) := by simp only [q11EdgeS005G001082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P06LogH3 = N3.frac (49031549574321448773131556204530230238107426939165) (336768906369407739108133414725499112234264617878159) := by simp only [q11EdgeS005G001082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (336768906369407739108133414725499112234264617878159 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1219869139699489714195775704942782785249239193461836501158341930892548108191 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (87495324024969988573681 : Int) * (49031549574321448773131556204530230238107426939165 : Int) * (1219869139699489714195775704942782785249239193461836501158341930892548108191 : Int) = (4290031317451634473175228080093595496945136156502456571069533573907116365 : Int) * 3622273661931822738737649 * 336768906369407739108133414725499112234264617878159 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH3) = N3.frac (4290031317451634473175228080093595496945136156502456571069533573907116365) (1219869139699489714195775704942782785249239193461836501158341930892548108191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1219869139699489714195775704942782785249239193461836501158341930892548108191 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6099345698497448570978878524713913926246195967309182505791709654462740540955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1219869139699489714195775704942782785249239193461836501158341930892548108191 + (4290031317451634473175228080093595496945136156502456571069533573907116365 : Int) * 5) * (6099345698497448570978878524713913926246195967309182505791709654462740540955 : Int) = (1241319296286747886561651845343250762733964874244348784013689598762083690016 : Int) * 5 * 1219869139699489714195775704942782785249239193461836501158341930892548108191 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH3)) = N3.frac (1241319296286747886561651845343250762733964874244348784013689598762083690016) (6099345698497448570978878524713913926246195967309182505791709654462740540955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6099345698497448570978878524713913926246195967309182505791709654462740540955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6099345698497448570978878524713913926246195967309182505791709654462740540955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1241319296286747886561651845343250762733964874244348784013689598762083690016 : Int) * 6099345698497448570978878524713913926246195967309182505791709654462740540955 = (1241319296286747886561651845343250762733964874244348784013689598762083690016 : Int) * 6099345698497448570978878524713913926246195967309182505791709654462740540955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH3)) = q11EdgeS005G001082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P06LogY ^ 2) 2 3 q11EdgeS005G001082P06LogH3 q11EdgeS005G001082P06LogH2 q11EdgeS005G001082P06LogH3_exact hBridge32
theorem q11EdgeS005G001082P06LogH1_exact : hsum (q11EdgeS005G001082P06LogY ^ 2) 1 5 = q11EdgeS005G001082P06LogH1 := by
  have hBridge1 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge8 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P06LogH1 = N3.frac (7473109393608544814432420787337859353269299522243522315043060719004453547756784302824817950541707161) (22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795) := by simp only [q11EdgeS005G001082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P06LogH2 = N3.frac (1241319296286747886561651845343250762733964874244348784013689598762083690016) (6099345698497448570978878524713913926246195967309182505791709654462740540955) := by simp only [q11EdgeS005G001082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6099345698497448570978878524713913926246195967309182505791709654462740540955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (87495324024969988573681 : Int) * (1241319296286747886561651845343250762733964874244348784013689598762083690016 : Int) * (22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 : Int) = (108609634047056731885596808683053238847629202191447942944570393105127187251636992486126173180068896 : Int) * 3622273661931822738737649 * 6099345698497448570978878524713913926246195967309182505791709654462740540955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH2) = N3.frac (108609634047056731885596808683053238847629202191447942944570393105127187251636992486126173180068896) (22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 + (108609634047056731885596808683053238847629202191447942944570393105127187251636992486126173180068896 : Int) * 3) * (22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 : Int) = (7473109393608544814432420787337859353269299522243522315043060719004453547756784302824817950541707161 : Int) * 3 * 22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH2)) = N3.frac (7473109393608544814432420787337859353269299522243522315043060719004453547756784302824817950541707161) (22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7473109393608544814432420787337859353269299522243522315043060719004453547756784302824817950541707161 : Int) * 22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 = (7473109393608544814432420787337859353269299522243522315043060719004453547756784302824817950541707161 : Int) * 22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH2)) = q11EdgeS005G001082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P06LogY ^ 2) 1 4 q11EdgeS005G001082P06LogH2 q11EdgeS005G001082P06LogH1 q11EdgeS005G001082P06LogH2_exact hBridge32
theorem q11EdgeS005G001082P06LogH0_exact : hsum (q11EdgeS005G001082P06LogY ^ 2) 0 6 = q11EdgeS005G001082P06LogH0 := by
  have hBridge1 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge8 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P06LogH0 = N3.frac (80682562664956285194161851097616406637924287708790385891717931393884435240309622956673899312457652229808286572405115197446596) (80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955) := by simp only [q11EdgeS005G001082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P06LogH1 = N3.frac (7473109393608544814432420787337859353269299522243522315043060719004453547756784302824817950541707161) (22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795) := by simp only [q11EdgeS005G001082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (87495324024969988573681 : Int) * (7473109393608544814432420787337859353269299522243522315043060719004453547756784302824817950541707161 : Int) * (80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 : Int) = (653862127867826613875558043641044473139910310649334853337634176065511191456960009147009808514446489520870571994401173829641 : Int) * 3622273661931822738737649 * 22093499278684464247640471935964418343265010960156223116295470977697979081515441931016075332084914795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH1) = N3.frac (653862127867826613875558043641044473139910310649334853337634176065511191456960009147009808514446489520870571994401173829641) (80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 + (653862127867826613875558043641044473139910310649334853337634176065511191456960009147009808514446489520870571994401173829641 : Int) * 1) * (80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 : Int) = (80682562664956285194161851097616406637924287708790385891717931393884435240309622956673899312457652229808286572405115197446596 : Int) * 1 * 80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH1)) = N3.frac (80682562664956285194161851097616406637924287708790385891717931393884435240309622956673899312457652229808286572405115197446596) (80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (80682562664956285194161851097616406637924287708790385891717931393884435240309622956673899312457652229808286572405115197446596 : Int) * 80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 = (80682562664956285194161851097616406637924287708790385891717931393884435240309622956673899312457652229808286572405115197446596 : Int) * 80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P06LogY ^ 2) * q11EdgeS005G001082P06LogH1)) = q11EdgeS005G001082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P06LogY ^ 2) 0 5 q11EdgeS005G001082P06LogH1 q11EdgeS005G001082P06LogH0 q11EdgeS005G001082P06LogH1_exact hBridge32
theorem q11EdgeS005G001082P06LogP0_exact : (q11EdgeS005G001082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P06LogP0 := by
  have hBridge1 : q11EdgeS005G001082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082P06LogP1_exact : (q11EdgeS005G001082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P06LogP1 := by
  have hBridge1 : q11EdgeS005G001082P06LogP1 = N3.frac (87495324024969988573681) (3622273661931822738737649) := by simp only [q11EdgeS005G001082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge10 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (87495324024969988573681 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1 * 3622273661931822738737649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P06LogP0 * (q11EdgeS005G001082P06LogY ^ 2)) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (87495324024969988573681 : Int) * 3622273661931822738737649 = (87495324024969988573681 : Int) * 3622273661931822738737649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P06LogP0 * (q11EdgeS005G001082P06LogY ^ 2)) = q11EdgeS005G001082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P06LogY ^ 2) 0 q11EdgeS005G001082P06LogP0 q11EdgeS005G001082P06LogP1 q11EdgeS005G001082P06LogP0_exact hBridge19
theorem q11EdgeS005G001082P06LogP2_exact : (q11EdgeS005G001082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P06LogP2 := by
  have hBridge1 : q11EdgeS005G001082P06LogP2 = N3.frac (7655431726234490481684534264657759700765889761) (13120866481924976848368834339954510866270050047201) := by simp only [q11EdgeS005G001082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P06LogP1 = N3.frac (87495324024969988573681) (3622273661931822738737649) := by simp only [q11EdgeS005G001082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge10 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge9.trans hBridge8
  have hInt11 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13120866481924976848368834339954510866270050047201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (87495324024969988573681 : Int) * (87495324024969988573681 : Int) * (13120866481924976848368834339954510866270050047201 : Int) = (7655431726234490481684534264657759700765889761 : Int) * 3622273661931822738737649 * 3622273661931822738737649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P06LogP1 * (q11EdgeS005G001082P06LogY ^ 2)) = N3.frac (7655431726234490481684534264657759700765889761) (13120866481924976848368834339954510866270050047201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13120866481924976848368834339954510866270050047201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13120866481924976848368834339954510866270050047201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7655431726234490481684534264657759700765889761 : Int) * 13120866481924976848368834339954510866270050047201 = (7655431726234490481684534264657759700765889761 : Int) * 13120866481924976848368834339954510866270050047201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P06LogP1 * (q11EdgeS005G001082P06LogY ^ 2)) = q11EdgeS005G001082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P06LogY ^ 2) 1 q11EdgeS005G001082P06LogP1 q11EdgeS005G001082P06LogP2 q11EdgeS005G001082P06LogP1_exact hBridge19
theorem q11EdgeS005G001082P06LogP3_exact : (q11EdgeS005G001082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P06LogP3 := by
  have hBridge1 : q11EdgeS005G001082P06LogP3 = N3.frac (669814479437922087400574631927038208530012958105113665036569271980241) (47527369079200897955679572919848679944775552992019603941234101203605770449) := by simp only [q11EdgeS005G001082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P06LogP2 = N3.frac (7655431726234490481684534264657759700765889761) (13120866481924976848368834339954510866270050047201) := by simp only [q11EdgeS005G001082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge10 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge9.trans hBridge8
  have hInt11 : (13120866481924976848368834339954510866270050047201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47527369079200897955679572919848679944775552992019603941234101203605770449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7655431726234490481684534264657759700765889761 : Int) * (87495324024969988573681 : Int) * (47527369079200897955679572919848679944775552992019603941234101203605770449 : Int) = (669814479437922087400574631927038208530012958105113665036569271980241 : Int) * 13120866481924976848368834339954510866270050047201 * 3622273661931822738737649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P06LogP2 * (q11EdgeS005G001082P06LogY ^ 2)) = N3.frac (669814479437922087400574631927038208530012958105113665036569271980241) (47527369079200897955679572919848679944775552992019603941234101203605770449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47527369079200897955679572919848679944775552992019603941234101203605770449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (47527369079200897955679572919848679944775552992019603941234101203605770449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (669814479437922087400574631927038208530012958105113665036569271980241 : Int) * 47527369079200897955679572919848679944775552992019603941234101203605770449 = (669814479437922087400574631927038208530012958105113665036569271980241 : Int) * 47527369079200897955679572919848679944775552992019603941234101203605770449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P06LogP2 * (q11EdgeS005G001082P06LogY ^ 2)) = q11EdgeS005G001082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P06LogY ^ 2) 2 q11EdgeS005G001082P06LogP2 q11EdgeS005G001082P06LogP3 q11EdgeS005G001082P06LogP2_exact hBridge19
theorem q11EdgeS005G001082P06LogP4_exact : (q11EdgeS005G001082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P06LogP4 := by
  have hBridge1 : q11EdgeS005G001082P06LogP4 = N3.frac (58605634915037590821920596852390833190084663854676473890637655073654174647443450526004637121) (172157137236502318812782898202320142934532552936282258049055618008036200635185261800125262327934401) := by simp only [q11EdgeS005G001082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P06LogP3 = N3.frac (669814479437922087400574631927038208530012958105113665036569271980241) (47527369079200897955679572919848679944775552992019603941234101203605770449) := by simp only [q11EdgeS005G001082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge10 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge9.trans hBridge8
  have hInt11 : (47527369079200897955679572919848679944775552992019603941234101203605770449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (172157137236502318812782898202320142934532552936282258049055618008036200635185261800125262327934401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (669814479437922087400574631927038208530012958105113665036569271980241 : Int) * (87495324024969988573681 : Int) * (172157137236502318812782898202320142934532552936282258049055618008036200635185261800125262327934401 : Int) = (58605634915037590821920596852390833190084663854676473890637655073654174647443450526004637121 : Int) * 47527369079200897955679572919848679944775552992019603941234101203605770449 * 3622273661931822738737649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P06LogP3 * (q11EdgeS005G001082P06LogY ^ 2)) = N3.frac (58605634915037590821920596852390833190084663854676473890637655073654174647443450526004637121) (172157137236502318812782898202320142934532552936282258049055618008036200635185261800125262327934401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (172157137236502318812782898202320142934532552936282258049055618008036200635185261800125262327934401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (172157137236502318812782898202320142934532552936282258049055618008036200635185261800125262327934401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (58605634915037590821920596852390833190084663854676473890637655073654174647443450526004637121 : Int) * 172157137236502318812782898202320142934532552936282258049055618008036200635185261800125262327934401 = (58605634915037590821920596852390833190084663854676473890637655073654174647443450526004637121 : Int) * 172157137236502318812782898202320142934532552936282258049055618008036200635185261800125262327934401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P06LogP3 * (q11EdgeS005G001082P06LogY ^ 2)) = q11EdgeS005G001082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P06LogY ^ 2) 3 q11EdgeS005G001082P06LogP3 q11EdgeS005G001082P06LogP4 q11EdgeS005G001082P06LogP3_exact hBridge19
theorem q11EdgeS005G001082P06LogP5_exact : (q11EdgeS005G001082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P06LogP5 := by
  have hBridge1 : q11EdgeS005G001082P06LogP5 = N3.frac (5127719016580308515325177829939263705263678050338848348995147539015805652322834932856313906637257822064590776212401) (623600263925364612313919166654353471413904239466034163935430887411576031549501269720988749381375629145096748055148420963249) := by simp only [q11EdgeS005G001082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P06LogP4 = N3.frac (58605634915037590821920596852390833190084663854676473890637655073654174647443450526004637121) (172157137236502318812782898202320142934532552936282258049055618008036200635185261800125262327934401) := by simp only [q11EdgeS005G001082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge10 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge9.trans hBridge8
  have hInt11 : (172157137236502318812782898202320142934532552936282258049055618008036200635185261800125262327934401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (623600263925364612313919166654353471413904239466034163935430887411576031549501269720988749381375629145096748055148420963249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58605634915037590821920596852390833190084663854676473890637655073654174647443450526004637121 : Int) * (87495324024969988573681 : Int) * (623600263925364612313919166654353471413904239466034163935430887411576031549501269720988749381375629145096748055148420963249 : Int) = (5127719016580308515325177829939263705263678050338848348995147539015805652322834932856313906637257822064590776212401 : Int) * 172157137236502318812782898202320142934532552936282258049055618008036200635185261800125262327934401 * 3622273661931822738737649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P06LogP4 * (q11EdgeS005G001082P06LogY ^ 2)) = N3.frac (5127719016580308515325177829939263705263678050338848348995147539015805652322834932856313906637257822064590776212401) (623600263925364612313919166654353471413904239466034163935430887411576031549501269720988749381375629145096748055148420963249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (623600263925364612313919166654353471413904239466034163935430887411576031549501269720988749381375629145096748055148420963249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (623600263925364612313919166654353471413904239466034163935430887411576031549501269720988749381375629145096748055148420963249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5127719016580308515325177829939263705263678050338848348995147539015805652322834932856313906637257822064590776212401 : Int) * 623600263925364612313919166654353471413904239466034163935430887411576031549501269720988749381375629145096748055148420963249 = (5127719016580308515325177829939263705263678050338848348995147539015805652322834932856313906637257822064590776212401 : Int) * 623600263925364612313919166654353471413904239466034163935430887411576031549501269720988749381375629145096748055148420963249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P06LogP4 * (q11EdgeS005G001082P06LogY ^ 2)) = q11EdgeS005G001082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P06LogY ^ 2) 4 q11EdgeS005G001082P06LogP4 q11EdgeS005G001082P06LogP5 q11EdgeS005G001082P06LogP4_exact hBridge19
theorem q11EdgeS005G001082P06LogP6_exact : (q11EdgeS005G001082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P06LogP6 := by
  have hBridge1 : q11EdgeS005G001082P06LogP6 = N3.frac (448651436864694550821392477402928254105198814552742165534392035158660062478357229327741193536551854701984185335543189839694839509494418081) (2258850811590581610814639652834080024777789866510178419673510069134543025291094636278286669543833280023754772725796103211813149409072458130881661601) := by simp only [q11EdgeS005G001082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P06LogP5 = N3.frac (5127719016580308515325177829939263705263678050338848348995147539015805652322834932856313906637257822064590776212401) (623600263925364612313919166654353471413904239466034163935430887411576031549501269720988749381375629145096748055148420963249) := by simp only [q11EdgeS005G001082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge10 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge9.trans hBridge8
  have hInt11 : (623600263925364612313919166654353471413904239466034163935430887411576031549501269720988749381375629145096748055148420963249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2258850811590581610814639652834080024777789866510178419673510069134543025291094636278286669543833280023754772725796103211813149409072458130881661601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5127719016580308515325177829939263705263678050338848348995147539015805652322834932856313906637257822064590776212401 : Int) * (87495324024969988573681 : Int) * (2258850811590581610814639652834080024777789866510178419673510069134543025291094636278286669543833280023754772725796103211813149409072458130881661601 : Int) = (448651436864694550821392477402928254105198814552742165534392035158660062478357229327741193536551854701984185335543189839694839509494418081 : Int) * 623600263925364612313919166654353471413904239466034163935430887411576031549501269720988749381375629145096748055148420963249 * 3622273661931822738737649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P06LogP5 * (q11EdgeS005G001082P06LogY ^ 2)) = N3.frac (448651436864694550821392477402928254105198814552742165534392035158660062478357229327741193536551854701984185335543189839694839509494418081) (2258850811590581610814639652834080024777789866510178419673510069134543025291094636278286669543833280023754772725796103211813149409072458130881661601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2258850811590581610814639652834080024777789866510178419673510069134543025291094636278286669543833280023754772725796103211813149409072458130881661601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2258850811590581610814639652834080024777789866510178419673510069134543025291094636278286669543833280023754772725796103211813149409072458130881661601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (448651436864694550821392477402928254105198814552742165534392035158660062478357229327741193536551854701984185335543189839694839509494418081 : Int) * 2258850811590581610814639652834080024777789866510178419673510069134543025291094636278286669543833280023754772725796103211813149409072458130881661601 = (448651436864694550821392477402928254105198814552742165534392035158660062478357229327741193536551854701984185335543189839694839509494418081 : Int) * 2258850811590581610814639652834080024777789866510178419673510069134543025291094636278286669543833280023754772725796103211813149409072458130881661601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P06LogP5 * (q11EdgeS005G001082P06LogY ^ 2)) = q11EdgeS005G001082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P06LogY ^ 2) 5 q11EdgeS005G001082P06LogP5 q11EdgeS005G001082P06LogP6 q11EdgeS005G001082P06LogP5_exact hBridge19
def q11EdgeS005G001082P06LogPositive : QI := ⟨((104390712257 : Rat) / 274877906944), ((208781424585 : Rat) / 549755813888)⟩
theorem q11EdgeS005G001082P06LogPositive_exact : logPos q11EdgeS005G001082P06LogArgument q11EdgeS005G001082P06LogK = q11EdgeS005G001082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082P06LogArgument q11EdgeS005G001082P06LogK q11EdgeS005G001082P06LogDown q11EdgeS005G001082P06LogUp q11EdgeS005G001082P06LogY q11EdgeS005G001082P06LogH0 q11EdgeS005G001082P06LogP6 q11EdgeS005G001082P06LogPositive
    q11EdgeS005G001082P06LogDown_exact q11EdgeS005G001082P06LogUp_exact q11EdgeS005G001082P06LogY_exact q11EdgeS005G001082P06LogH0_exact q11EdgeS005G001082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P06LogDown = N3.frac (803715542567) (1099511627776) := by simp only [q11EdgeS005G001082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P06LogUp = N3.frac (100464442821) (137438953472) := by simp only [q11EdgeS005G001082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P06LogY = N3.frac (-295796085209) (1903227170343) := by simp only [q11EdgeS005G001082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082P06LogH0 = N3.frac (80682562664956285194161851097616406637924287708790385891717931393884435240309622956673899312457652229808286572405115197446596) (80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955) := by simp only [q11EdgeS005G001082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P06LogP6 = N3.frac (448651436864694550821392477402928254105198814552742165534392035158660062478357229327741193536551854701984185335543189839694839509494418081) (2258850811590581610814639652834080024777789866510178419673510069134543025291094636278286669543833280023754772725796103211813149409072458130881661601) := by simp only [q11EdgeS005G001082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (803715542567 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1903227170343 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-295796085209 : Int) * 1 < (0 : Int) * 1903227170343 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G001082P06LogY) = N3.frac (295796085209) (1903227170343) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-295796085209) (1903227170343))
  have hInt18 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-295796085209 : Int) * (80682562664956285194161851097616406637924287708790385891717931393884435240309622956673899312457652229808286572405115197446596 : Int) * (152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565 : Int) = (-23865586180923891453552404016607712794667845817999992363546588681978656547841467623634975236254010214172460784705434003011374169642998564 : Int) * 1903227170343 * 80028700537088458580286293053975362164784377398141051038380297217818924048852662947526889503943205740287416000410714023616955 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogH0) = N3.frac (-23865586180923891453552404016607712794667845817999992363546588681978656547841467623634975236254010214172460784705434003011374169642998564) (152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-23865586180923891453552404016607712794667845817999992363546588681978656547841467623634975236254010214172460784705434003011374169642998564 : Int) * (152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565 : Int) = (-47731172361847782907104808033215425589335691635999984727093177363957313095682935247269950472508020428344921569410868006022748339285997128 : Int) * 1 * 152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogH0)) = N3.frac (-47731172361847782907104808033215425589335691635999984727093177363957313095682935247269950472508020428344921569410868006022748339285997128) (152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2258850811590581610814639652834080024777789866510178419673510069134543025291094636278286669543833280023754772725796103211813149409072458130881661601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4299106238370531666180357513542610006033452334991626574083278090793454624981156728480948330768087332144963143917057990557795114320268057060693247552661309099143 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (295796085209 : Int) * (448651436864694550821392477402928254105198814552742165534392035158660062478357229327741193536551854701984185335543189839694839509494418081 : Int) * (4299106238370531666180357513542610006033452334991626574083278090793454624981156728480948330768087332144963143917057990557795114320268057060693247552661309099143 : Int) = (132709338647969473158522590185908172877414992599328710821018209451801935675113418724569687870837252469475101386882781638122037798107990655197346263929 : Int) * 1903227170343 * 2258850811590581610814639652834080024777789866510178419673510069134543025291094636278286669543833280023754772725796103211813149409072458130881661601 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G001082P06LogY) * q11EdgeS005G001082P06LogP6) = N3.frac (132709338647969473158522590185908172877414992599328710821018209451801935675113418724569687870837252469475101386882781638122037798107990655197346263929) (4299106238370531666180357513542610006033452334991626574083278090793454624981156728480948330768087332144963143917057990557795114320268057060693247552661309099143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1903227170343 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-295796085209 : Int) * (-295796085209 : Int) * (3622273661931822738737649 : Int) = (87495324024969988573681 : Int) * 1903227170343 * 1903227170343 := by decide +kernel
  have hBridge37 : (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) = N3.frac (87495324024969988573681) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G001082P06LogY ^ 2) = (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogY) := pow_two q11EdgeS005G001082P06LogY
  have hBridge39 : (q11EdgeS005G001082P06LogY ^ 2) = N3.frac (87495324024969988573681) (3622273661931822738737649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3622273661931822738737649 - (87495324024969988573681 : Int) * 1) * (3622273661931822738737649 : Int) = (3534778337906852750163968 : Int) * 1 * 3622273661931822738737649 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G001082P06LogY ^ 2)) = N3.frac (3534778337906852750163968) (3622273661931822738737649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4299106238370531666180357513542610006033452334991626574083278090793454624981156728480948330768087332144963143917057990557795114320268057060693247552661309099143 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3622273661931822738737649 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4195262153563479520506692718929018504559278181490112588338764751362537745791234450494624915768676968259344248475274113345104482118539092407415511795994749566976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3534778337906852750163968 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (132709338647969473158522590185908172877414992599328710821018209451801935675113418724569687870837252469475101386882781638122037798107990655197346263929 : Int) * 3622273661931822738737649 * (4195262153563479520506692718929018504559278181490112588338764751362537745791234450494624915768676968259344248475274113345104482118539092407415511795994749566976 : Int) = (132709338647969473158522590185908172877414992599328710821018209451801935675113418724569687870837252469475101386882781638122037798107990655197346263929 : Int) * 4299106238370531666180357513542610006033452334991626574083278090793454624981156728480948330768087332144963143917057990557795114320268057060693247552661309099143 * (3534778337906852750163968 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G001082P06LogY) * q11EdgeS005G001082P06LogP6) / ((1 : Rat) - (q11EdgeS005G001082P06LogY ^ 2))) = N3.frac (132709338647969473158522590185908172877414992599328710821018209451801935675113418724569687870837252469475101386882781638122037798107990655197346263929) (4195262153563479520506692718929018504559278181490112588338764751362537745791234450494624915768676968259344248475274113345104482118539092407415511795994749566976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4195262153563479520506692718929018504559278181490112588338764751362537745791234450494624915768676968259344248475274113345104482118539092407415511795994749566976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2097631076781739760253346359464509252279639090745056294169382375681268872895617225247312457884338484129672124237637056672552241059269546203707755897997374783488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (132709338647969473158522590185908172877414992599328710821018209451801935675113418724569687870837252469475101386882781638122037798107990655197346263929 : Int) * (2097631076781739760253346359464509252279639090745056294169382375681268872895617225247312457884338484129672124237637056672552241059269546203707755897997374783488 : Int) = (132709338647969473158522590185908172877414992599328710821018209451801935675113418724569687870837252469475101386882781638122037798107990655197346263929 : Int) * 1 * 4195262153563479520506692718929018504559278181490112588338764751362537745791234450494624915768676968259344248475274113345104482118539092407415511795994749566976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G001082P06LogY) * q11EdgeS005G001082P06LogP6) / ((1 : Rat) - (q11EdgeS005G001082P06LogY ^ 2)))) = N3.frac (132709338647969473158522590185908172877414992599328710821018209451801935675113418724569687870837252469475101386882781638122037798107990655197346263929) (2097631076781739760253346359464509252279639090745056294169382375681268872895617225247312457884338484129672124237637056672552241059269546203707755897997374783488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G001082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G001082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G001082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((100464442821 : Int) * 1099511627776 - (803715542567 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G001082P06LogUp - q11EdgeS005G001082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (803715542567 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (803715542567 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (803715542567 : Int) = (1 : Int) * 1099511627776 * (803715542567 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P06LogUp - q11EdgeS005G001082P06LogDown) / q11EdgeS005G001082P06LogDown) = N3.frac (1) (803715542567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2097631076781739760253346359464509252279639090745056294169382375681268872895617225247312457884338484129672124237637056672552241059269546203707755897997374783488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (115369709222995686813934049770548008875380149990978096179316030662469788009258947388602185183638616627131966833070038116990373258259825041203926574389855613091840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-47731172361847782907104808033215425589335691635999984727093177363957313095682935247269950472508020428344921569410868006022748339285997128 : Int) * 2097631076781739760253346359464509252279639090745056294169382375681268872895617225247312457884338484129672124237637056672552241059269546203707755897997374783488 - (132709338647969473158522590185908172877414992599328710821018209451801935675113418724569687870837252469475101386882781638122037798107990655197346263929 : Int) * 152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565) * (115369709222995686813934049770548008875380149990978096179316030662469788009258947388602185183638616627131966833070038116990373258259825041203926574389855613091840 : Int) = (-36154095887489973604867964031909865988426718554874512781952493415693680337953585484002951242426166141578008847769961272151056845086592606342280986260485839605503 : Int) * 152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565 * 2097631076781739760253346359464509252279639090745056294169382375681268872895617225247312457884338484129672124237637056672552241059269546203707755897997374783488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P06LogY) * q11EdgeS005G001082P06LogP6) / ((1 : Rat) - (q11EdgeS005G001082P06LogY ^ 2))))) = N3.frac (-36154095887489973604867964031909865988426718554874512781952493415693680337953585484002951242426166141578008847769961272151056845086592606342280986260485839605503) (115369709222995686813934049770548008875380149990978096179316030662469788009258947388602185183638616627131966833070038116990373258259825041203926574389855613091840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G001082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (115369709222995686813934049770548008875380149990978096179316030662469788009258947388602185183638616627131966833070038116990373258259825041203926574389855613091840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (11002512857722824746507077195219803702867522238824662797862628046271303940702337969646662252773152983391949351603511630724942518068296913261788041533456384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-36154095887489973604867964031909865988426718554874512781952493415693680337953585484002951242426166141578008847769961272151056845086592606342280986260485839605503 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 115369709222995686813934049770548008875380149990978096179316030662469788009258947388602185183638616627131966833070038116990373258259825041203926574389855613091840) * (11002512857722824746507077195219803702867522238824662797862628046271303940702337969646662252773152983391949351603511630724942518068296913261788041533456384000000000000000000000 : Int) = (4178437498326321162280392244072900946041048671982477217360237826384304557856271049922362834533433707656334267007381103207446532008531134335348578203403495703540186526285608753 : Int) * 115369709222995686813934049770548008875380149990978096179316030662469788009258947388602185183638616627131966833070038116990373258259825041203926574389855613091840 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P06LogY) * q11EdgeS005G001082P06LogP6) / ((1 : Rat) - (q11EdgeS005G001082P06LogY ^ 2))))) + ((q11EdgeS005G001082P06LogK : Rat) * L2.lo)) = N3.frac (4178437498326321162280392244072900946041048671982477217360237826384304557856271049922362834533433707656334267007381103207446532008531134335348578203403495703540186526285608753) (11002512857722824746507077195219803702867522238824662797862628046271303940702337969646662252773152983391949351603511630724942518068296913261788041533456384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2097631076781739760253346359464509252279639090745056294169382375681268872895617225247312457884338484129672124237637056672552241059269546203707755897997374783488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (16481387031856526687704864252935429839340021427282585168473718666067112572751278198371740740519802375304566690438576873855767608322832148743418082055693659013120 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-47731172361847782907104808033215425589335691635999984727093177363957313095682935247269950472508020428344921569410868006022748339285997128 : Int) * 2097631076781739760253346359464509252279639090745056294169382375681268872895617225247312457884338484129672124237637056672552241059269546203707755897997374783488 + (132709338647969473158522590185908172877414992599328710821018209451801935675113418724569687870837252469475101386882781638122037798107990655197346263929 : Int) * 152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565) * (16481387031856526687704864252935429839340021427282585168473718666067112572751278198371740740519802375304566690438576873855767608322832148743418082055693659013120 : Int) = (-5164870838984563764798760283496054438282402791194123370860905032197382471179338937105782168960500067969415868018242874227707266413309778364343144884111107224759 : Int) * 152312797269430191347641840611946384300121193478196997276164474963792826335654686397341923800494254401667493309992985776988685338767965565 * 2097631076781739760253346359464509252279639090745056294169382375681268872895617225247312457884338484129672124237637056672552241059269546203707755897997374783488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P06LogY) * q11EdgeS005G001082P06LogP6) / ((1 : Rat) - (q11EdgeS005G001082P06LogY ^ 2))))) = N3.frac (-5164870838984563764798760283496054438282402791194123370860905032197382471179338937105782168960500067969415868018242874227707266413309778364343144884111107224759) (16481387031856526687704864252935429839340021427282585168473718666067112572751278198371740740519802375304566690438576873855767608322832148743418082055693659013120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16481387031856526687704864252935429839340021427282585168473718666067112572751278198371740740519802375304566690438576873855767608322832148743418082055693659013120 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (803715542567 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (115369709222995686813934049770548008875380149990978096179316030662469788009258947388602185183638616627131966833070038116990373258259825041203926574389855613091840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5164870838984563764798760283496054438282402791194123370860905032197382471179338937105782168960500067969415868018242874227707266413309778364343144884111107224759 : Int) * 803715542567 + (1 : Int) * 16481387031856526687704864252935429839340021427282585168473718666067112572751278198371740740519802375304566690438576873855767608322832148743418082055693659013120) * (115369709222995686813934049770548008875380149990978096179316030662469788009258947388602185183638616627131966833070038116990373258259825041203926574389855613091840 : Int) = (-36154095872748400903599755917844399784030860184398751678350373897689639263906791774757206012220028283993743538472974795167114312357054809515805129774431694401793 : Int) * 16481387031856526687704864252935429839340021427282585168473718666067112572751278198371740740519802375304566690438576873855767608322832148743418082055693659013120 * 803715542567 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P06LogY) * q11EdgeS005G001082P06LogP6) / ((1 : Rat) - (q11EdgeS005G001082P06LogY ^ 2))))) + ((q11EdgeS005G001082P06LogUp - q11EdgeS005G001082P06LogDown) / q11EdgeS005G001082P06LogDown)) = N3.frac (-36154095872748400903599755917844399784030860184398751678350373897689639263906791774757206012220028283993743538472974795167114312357054809515805129774431694401793) (115369709222995686813934049770548008875380149990978096179316030662469788009258947388602185183638616627131966833070038116990373258259825041203926574389855613091840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G001082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (115369709222995686813934049770548008875380149990978096179316030662469788009258947388602185183638616627131966833070038116990373258259825041203926574389855613091840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (11002512857722824746507077195219803702867522238824662797862628046271303940702337969646662252773152983391949351603511630724942518068296913261788041533456384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-36154095872748400903599755917844399784030860184398751678350373897689639263906791774757206012220028283993743538472974795167114312357054809515805129774431694401793 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 115369709222995686813934049770548008875380149990978096179316030662469788009258947388602185183638616627131966833070038116990373258259825041203926574389855613091840) * (11002512857722824746507077195219803702867522238824662797862628046271303940702337969646662252773152983391949351603511630724942518068296913261788041533456384000000000000000000000 : Int) = (4178437499732187089154894218492348071591298956200913373869398790205240681725795980867589028744954551636443242845148236310919670776022268496674627030032559333159205707955783887 : Int) * 115369709222995686813934049770548008875380149990978096179316030662469788009258947388602185183638616627131966833070038116990373258259825041203926574389855613091840 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P06LogY) * q11EdgeS005G001082P06LogP6) / ((1 : Rat) - (q11EdgeS005G001082P06LogY ^ 2))))) + ((q11EdgeS005G001082P06LogUp - q11EdgeS005G001082P06LogDown) / q11EdgeS005G001082P06LogDown)) + ((q11EdgeS005G001082P06LogK : Rat) * L2.hi)) = N3.frac (4178437499732187089154894218492348071591298956200913373869398790205240681725795980867589028744954551636443242845148236310919670776022268496674627030032559333159205707955783887) (11002512857722824746507077195219803702867522238824662797862628046271303940702337969646662252773152983391949351603511630724942518068296913261788041533456384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11002512857722824746507077195219803702867522238824662797862628046271303940702337969646662252773152983391949351603511630724942518068296913261788041533456384000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (417562849028 : Int) * 11002512857722824746507077195219803702867522238824662797862628046271303940702337969646662252773152983391949351603511630724942518068296913261788041533456384000000000000000000000 ≤ (4178437498326321162280392244072900946041048671982477217360237826384304557856271049922362834533433707656334267007381103207446532008531134335348578203403495703540186526285608753 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (4178437498326321162280392244072900946041048671982477217360237826384304557856271049922362834533433707656334267007381103207446532008531134335348578203403495703540186526285608753 : Int) * 1099511627776 < ((417562849028 : Int)+1) * 11002512857722824746507077195219803702867522238824662797862628046271303940702337969646662252773152983391949351603511630724942518068296913261788041533456384000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P06LogY) * q11EdgeS005G001082P06LogP6) / ((1 : Rat) - (q11EdgeS005G001082P06LogY ^ 2))))) + ((q11EdgeS005G001082P06LogK : Rat) * L2.lo))) = N3.frac (417562849028) 1099511627776 := root129_rdn_cert (417562849028 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11002512857722824746507077195219803702867522238824662797862628046271303940702337969646662252773152983391949351603511630724942518068296913261788041533456384000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((417562849170 : Int)-1) * 11002512857722824746507077195219803702867522238824662797862628046271303940702337969646662252773152983391949351603511630724942518068296913261788041533456384000000000000000000000 < (4178437499732187089154894218492348071591298956200913373869398790205240681725795980867589028744954551636443242845148236310919670776022268496674627030032559333159205707955783887 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (4178437499732187089154894218492348071591298956200913373869398790205240681725795980867589028744954551636443242845148236310919670776022268496674627030032559333159205707955783887 : Int) * 1099511627776 ≤ (417562849170 : Int) * 11002512857722824746507077195219803702867522238824662797862628046271303940702337969646662252773152983391949351603511630724942518068296913261788041533456384000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P06LogY) * q11EdgeS005G001082P06LogP6) / ((1 : Rat) - (q11EdgeS005G001082P06LogY ^ 2))))) + ((q11EdgeS005G001082P06LogUp - q11EdgeS005G001082P06LogDown) / q11EdgeS005G001082P06LogDown)) + ((q11EdgeS005G001082P06LogK : Rat) * L2.hi))) = N3.frac (417562849170) 1099511627776 := root129_rup_cert (417562849170 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G001082P06LogPositive.lo = N3.frac (104390712257) (274877906944) := by simp only [q11EdgeS005G001082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G001082P06LogPositive.hi = N3.frac (208781424585) (549755813888) := by simp only [q11EdgeS005G001082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (417562849028 : Int) * 274877906944 = (104390712257 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P06LogY) * q11EdgeS005G001082P06LogP6) / ((1 : Rat) - (q11EdgeS005G001082P06LogY ^ 2))))) + ((q11EdgeS005G001082P06LogK : Rat) * L2.lo))) = q11EdgeS005G001082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (417562849170 : Int) * 549755813888 = (208781424585 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G001082P06LogY * q11EdgeS005G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P06LogY) * q11EdgeS005G001082P06LogP6) / ((1 : Rat) - (q11EdgeS005G001082P06LogY ^ 2))))) + ((q11EdgeS005G001082P06LogUp - q11EdgeS005G001082P06LogDown) / q11EdgeS005G001082P06LogDown)) + ((q11EdgeS005G001082P06LogK : Rat) * L2.hi))) = q11EdgeS005G001082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G001082P06LogValue : QI := ⟨((104390712257 : Rat) / 274877906944), ((208781424585 : Rat) / 549755813888)⟩
theorem q11EdgeS005G001082P06LogValue_exact : logI q11EdgeS005G001082P06LogArgument = q11EdgeS005G001082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082P06LogArgument q11EdgeS005G001082P06LogK q11EdgeS005G001082P06LogPositive q11EdgeS005G001082P06LogValue q11EdgeS005G001082P06LogK_exact q11EdgeS005G001082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P06LogArgument = N3.frac (84713418834536119388114646044722654171438081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57945494459214397845373122565911102025000000 < (84713418834536119388114646044722654171438081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P06LogPositive.lo = N3.frac (104390712257) (274877906944) := by simp only [q11EdgeS005G001082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082P06LogPositive.hi = N3.frac (208781424585) (549755813888) := by simp only [q11EdgeS005G001082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082P06LogValue.lo = N3.frac (104390712257) (274877906944) := by simp only [q11EdgeS005G001082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082P06LogValue.hi = N3.frac (208781424585) (549755813888) := by simp only [q11EdgeS005G001082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (104390712257 : Int) * 274877906944 = (104390712257 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P06LogPositive.lo = q11EdgeS005G001082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (208781424585 : Int) * 549755813888 = (208781424585 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082P06LogPositive.hi = q11EdgeS005G001082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082P06AtanMagnitude : Rat := ((4027454690450054090241 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082P06AtanReduced : Rat := ((4027454690450054090241 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082P06AtanRatio : Rat := ((-221142065949891819518 : Rat) / 20579557584150054090241)
def q11EdgeS005G001082P06AtanDown : Rat := ((-2953759719 : Rat) / 274877906944)
def q11EdgeS005G001082P06AtanUp : Rat := ((-11815038875 : Rat) / 1099511627776)
def q11EdgeS005G001082P06AtanIndex : Nat := 2
theorem q11EdgeS005G001082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082P06AtanArgument = q11EdgeS005G001082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082P06AtanArgument = N3.frac (4027454690450054090241) (8276051446850000000000) := by simp only [q11EdgeS005G001082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8276051446850000000000 ≤ (4027454690450054090241 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P06AtanMagnitude = N3.frac (4027454690450054090241) (8276051446850000000000) := by simp only [q11EdgeS005G001082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4027454690450054090241 : Int) * 8276051446850000000000 = (4027454690450054090241 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P06AtanArgument = q11EdgeS005G001082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082P06AtanMagnitude = q11EdgeS005G001082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G001082P06AtanMagnitude = N3.frac (4027454690450054090241) (8276051446850000000000) := by simp only [q11EdgeS005G001082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (4027454690450054090241 : Int) * 1 ≤ (1 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G001082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P06AtanReduced = N3.frac (4027454690450054090241) (8276051446850000000000) := by simp only [q11EdgeS005G001082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4027454690450054090241 : Int) * 8276051446850000000000 = (4027454690450054090241 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P06AtanMagnitude = q11EdgeS005G001082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P06AtanIndex_exact : atIdx q11EdgeS005G001082P06AtanReduced = q11EdgeS005G001082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G001082P06AtanReduced = N3.frac (4027454690450054090241) (8276051446850000000000) := by simp only [q11EdgeS005G001082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 8276051446850000000000 ≤ (4027454690450054090241 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 8276051446850000000000 ≤ (4027454690450054090241 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (4027454690450054090241 : Int) * 8 < (5 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G001082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G001082P06AtanIndex]
theorem q11EdgeS005G001082P06AtanRatio_exact : (q11EdgeS005G001082P06AtanReduced - (q11EdgeS005G001082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082P06AtanReduced * ((q11EdgeS005G001082P06AtanIndex : Rat) / 4)) = q11EdgeS005G001082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G001082P06AtanReduced = N3.frac (4027454690450054090241) (8276051446850000000000) := by simp only [q11EdgeS005G001082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G001082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G001082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G001082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4027454690450054090241 : Int) * 2 - (1 : Int) * 8276051446850000000000) * (8276051446850000000000 : Int) = (-110571032974945909759 : Int) * 8276051446850000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082P06AtanReduced - ((q11EdgeS005G001082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-110571032974945909759) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16552102893700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4027454690450054090241 : Int) * (1 : Int) * (16552102893700000000000 : Int) = (4027454690450054090241 : Int) * 8276051446850000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P06AtanReduced * ((q11EdgeS005G001082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (4027454690450054090241) (16552102893700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16552102893700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16552102893700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 16552102893700000000000 + (4027454690450054090241 : Int) * 1) * (16552102893700000000000 : Int) = (20579557584150054090241 : Int) * 1 * 16552102893700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082P06AtanReduced * ((q11EdgeS005G001082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20579557584150054090241) (16552102893700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (16552102893700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20579557584150054090241 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20579557584150054090241 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-110571032974945909759 : Int) * 16552102893700000000000 * (20579557584150054090241 : Int) = (-221142065949891819518 : Int) * 8276051446850000000000 * (20579557584150054090241 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082P06AtanReduced - ((q11EdgeS005G001082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P06AtanReduced * ((q11EdgeS005G001082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-221142065949891819518) (20579557584150054090241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082P06AtanRatio = N3.frac (-221142065949891819518) (20579557584150054090241) := by simp only [q11EdgeS005G001082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (20579557584150054090241 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (20579557584150054090241 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-221142065949891819518 : Int) * 20579557584150054090241 = (-221142065949891819518 : Int) * 20579557584150054090241 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082P06AtanReduced - ((q11EdgeS005G001082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P06AtanReduced * ((q11EdgeS005G001082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082P06AtanDown_exact : rdn q11EdgeS005G001082P06AtanRatio = q11EdgeS005G001082P06AtanDown := by
  have hBridge1 : q11EdgeS005G001082P06AtanRatio = N3.frac (-221142065949891819518) (20579557584150054090241) := by simp only [q11EdgeS005G001082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20579557584150054090241 : Nat) := by decide +kernel
  have hInt3 : (-11815038876 : Int) * 20579557584150054090241 ≤ (-221142065949891819518 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-221142065949891819518 : Int) * 1099511627776 < ((-11815038876 : Int)+1) * 20579557584150054090241 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082P06AtanRatio) = N3.frac (-11815038876) 1099511627776 := root129_rdn_cert (-11815038876 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-11815038876 : Int) * 274877906944 = (-2953759719 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082P06AtanRatio) = q11EdgeS005G001082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082P06AtanUp_exact : rup q11EdgeS005G001082P06AtanRatio = q11EdgeS005G001082P06AtanUp := by
  have hBridge1 : q11EdgeS005G001082P06AtanRatio = N3.frac (-221142065949891819518) (20579557584150054090241) := by simp only [q11EdgeS005G001082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20579557584150054090241 : Nat) := by decide +kernel
  have hInt3 : ((-11815038875 : Int)-1) * 20579557584150054090241 < (-221142065949891819518 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-221142065949891819518 : Int) * 1099511627776 ≤ (-11815038875 : Int) * 20579557584150054090241 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082P06AtanRatio) = N3.frac (-11815038875) 1099511627776 := root129_rup_cert (-11815038875 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P06AtanUp = N3.frac (-11815038875) (1099511627776) := by simp only [q11EdgeS005G001082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-11815038875 : Int) * 1099511627776 = (-11815038875 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082P06AtanRatio) = q11EdgeS005G001082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082P06AtanH0 : Rat := ((948074283719863425559586017965346868954947446962722843221006123317006150159968094923224703823207045861891766183223117 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G001082P06AtanH1 : Rat := ((12547272322586119428771519381255954358734575003420535850037672181703397517054393269577299752489 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G001082P06AtanH2 : Rat := ((33211915033300496889547757182869361631107574980695777484496589659533037 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G001082P06AtanH3 : Rat := ((62793259023469227596244033248941163987170027815 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G001082P06AtanH4 : Rat := ((831057978716759274979847 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G001082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P06AtanP1 : Rat := ((8724696477586958961 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G001082P06AtanP2 : Rat := ((76120328626018289087705081615898199521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G001082P06AtanP3 : Rat := ((664126763036183526342374322119141501131199595789616857681 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G001082P06AtanP4 : Rat := ((5794304430133019390608761432035373191567999241885443470817524575209524629441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G001082P06AtanP5 : Rat := ((50553547451648065826645521904717067191497923855386606283290176551846749116585572113157599370801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G001082P06AtanP6 : Rat := ((441064357380919065448681824145178787459929691371594590732622704007961413551755533777394287851334460324016608697761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G001082P06AtanH6_exact : hsum (-q11EdgeS005G001082P06AtanDown ^ 2) 6 0 = q11EdgeS005G001082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge8 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (-8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082P06AtanH5_exact : hsum (-q11EdgeS005G001082P06AtanDown ^ 2) 5 1 = q11EdgeS005G001082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge8 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (-8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8724696477586958961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH6)) = q11EdgeS005G001082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P06AtanDown ^ 2) 5 0 q11EdgeS005G001082P06AtanH6 q11EdgeS005G001082P06AtanH5 q11EdgeS005G001082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_67d81833196ebea3 : q11EdgeS005G001082P06AtanH4 = N3.frac (831057978716759274979847) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanH4_exact : hsum (-q11EdgeS005G001082P06AtanDown ^ 2) 4 2 = q11EdgeS005G001082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge8 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (-8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P06AtanH4 = N3.frac (831057978716759274979847) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_67d81833196ebea3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8724696477586958961 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-8724696477586958961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH5) = N3.frac (-8724696477586958961) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-8724696477586958961 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831057978716759274979847 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH5)) = N3.frac (831057978716759274979847) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831057978716759274979847 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831057978716759274979847 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH5)) = q11EdgeS005G001082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P06AtanDown ^ 2) 4 1 q11EdgeS005G001082P06AtanH5 q11EdgeS005G001082P06AtanH4 q11EdgeS005G001082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_192a0106f32e612a : q11EdgeS005G001082P06AtanH3 = N3.frac (62793259023469227596244033248941163987170027815) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanH3_exact : hsum (-q11EdgeS005G001082P06AtanDown ^ 2) 3 3 = q11EdgeS005G001082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge8 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (-8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P06AtanH3 = N3.frac (62793259023469227596244033248941163987170027815) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_192a0106f32e612a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P06AtanH4 = N3.frac (831057978716759274979847) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_67d81833196ebea3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8724696477586958961 : Int) * (831057978716759274979847 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-805636513286738617221343833803144810117663 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH4) = N3.frac (-805636513286738617221343833803144810117663) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-805636513286738617221343833803144810117663 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62793259023469227596244033248941163987170027815 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH4)) = N3.frac (62793259023469227596244033248941163987170027815) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62793259023469227596244033248941163987170027815 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62793259023469227596244033248941163987170027815 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH4)) = q11EdgeS005G001082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P06AtanDown ^ 2) 3 2 q11EdgeS005G001082P06AtanH4 q11EdgeS005G001082P06AtanH3 q11EdgeS005G001082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cc3e788ea7e082da : q11EdgeS005G001082P06AtanH2 = N3.frac (33211915033300496889547757182869361631107574980695777484496589659533037) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanH2_exact : hsum (-q11EdgeS005G001082P06AtanDown ^ 2) 2 4 = q11EdgeS005G001082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge8 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (-8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P06AtanH2 = N3.frac (33211915033300496889547757182869361631107574980695777484496589659533037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cc3e788ea7e082da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P06AtanH3 = N3.frac (62793259023469227596244033248941163987170027815) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_192a0106f32e612a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8724696477586958961 : Int) * (62793259023469227596244033248941163987170027815 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-547852125818267496401080867764671762677389574841562444611633500215 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH3) = N3.frac (-547852125818267496401080867764671762677389574841562444611633500215) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-547852125818267496401080867764671762677389574841562444611633500215 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33211915033300496889547757182869361631107574980695777484496589659533037 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH3)) = N3.frac (33211915033300496889547757182869361631107574980695777484496589659533037) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33211915033300496889547757182869361631107574980695777484496589659533037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33211915033300496889547757182869361631107574980695777484496589659533037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH3)) = q11EdgeS005G001082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P06AtanDown ^ 2) 2 3 q11EdgeS005G001082P06AtanH3 q11EdgeS005G001082P06AtanH2 q11EdgeS005G001082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_099ce1f4425454f7 : q11EdgeS005G001082P06AtanH1 = N3.frac (12547272322586119428771519381255954358734575003420535850037672181703397517054393269577299752489) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanH1_exact : hsum (-q11EdgeS005G001082P06AtanDown ^ 2) 1 5 = q11EdgeS005G001082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge8 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (-8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P06AtanH1 = N3.frac (12547272322586119428771519381255954358734575003420535850037672181703397517054393269577299752489) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_099ce1f4425454f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P06AtanH2 = N3.frac (33211915033300496889547757182869361631107574980695777484496589659533037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cc3e788ea7e082da
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8724696477586958961 : Int) * (33211915033300496889547757182869361631107574980695777484496589659533037 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-289763878104954214035353115271704447490100520543817960317662106530429829253613504142694557 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH2) = N3.frac (-289763878104954214035353115271704447490100520543817960317662106530429829253613504142694557) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-289763878104954214035353115271704447490100520543817960317662106530429829253613504142694557 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12547272322586119428771519381255954358734575003420535850037672181703397517054393269577299752489 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH2)) = N3.frac (12547272322586119428771519381255954358734575003420535850037672181703397517054393269577299752489) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12547272322586119428771519381255954358734575003420535850037672181703397517054393269577299752489 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12547272322586119428771519381255954358734575003420535850037672181703397517054393269577299752489 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH2)) = q11EdgeS005G001082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P06AtanDown ^ 2) 1 4 q11EdgeS005G001082P06AtanH2 q11EdgeS005G001082P06AtanH1 q11EdgeS005G001082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dc8c9212cfdeaec6 : q11EdgeS005G001082P06AtanH0 = N3.frac (948074283719863425559586017965346868954947446962722843221006123317006150159968094923224703823207045861891766183223117) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanH0_exact : hsum (-q11EdgeS005G001082P06AtanDown ^ 2) 0 6 = q11EdgeS005G001082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge8 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (-8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P06AtanH0 = N3.frac (948074283719863425559586017965346868954947446962722843221006123317006150159968094923224703823207045861891766183223117) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dc8c9212cfdeaec6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P06AtanH1 = N3.frac (12547272322586119428771519381255954358734575003420535850037672181703397517054393269577299752489) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_099ce1f4425454f7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8724696477586958961 : Int) * (12547272322586119428771519381255954358734575003420535850037672181703397517054393269577299752489 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-36490380878730485878384444358838229783779232851967226499686722656529966683535413931077934961236745017719833534643 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH1) = N3.frac (-36490380878730485878384444358838229783779232851967226499686722656529966683535413931077934961236745017719833534643) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-36490380878730485878384444358838229783779232851967226499686722656529966683535413931077934961236745017719833534643 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948074283719863425559586017965346868954947446962722843221006123317006150159968094923224703823207045861891766183223117 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH1)) = N3.frac (948074283719863425559586017965346868954947446962722843221006123317006150159968094923224703823207045861891766183223117) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948074283719863425559586017965346868954947446962722843221006123317006150159968094923224703823207045861891766183223117 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948074283719863425559586017965346868954947446962722843221006123317006150159968094923224703823207045861891766183223117 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P06AtanDown ^ 2)) * q11EdgeS005G001082P06AtanH1)) = q11EdgeS005G001082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P06AtanDown ^ 2) 0 5 q11EdgeS005G001082P06AtanH1 q11EdgeS005G001082P06AtanH0 q11EdgeS005G001082P06AtanH1_exact hBridge33
theorem q11EdgeS005G001082P06AtanP0_exact : (q11EdgeS005G001082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G001082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e1cebd499b8cb6f5 : q11EdgeS005G001082P06AtanP1 = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanP1_exact : (q11EdgeS005G001082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G001082P06AtanP1 = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e1cebd499b8cb6f5
  have hBridge2 : q11EdgeS005G001082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge10 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8724696477586958961 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P06AtanP0 * (q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8724696477586958961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (8724696477586958961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P06AtanP0 * (q11EdgeS005G001082P06AtanDown ^ 2)) = q11EdgeS005G001082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P06AtanDown ^ 2) 0 q11EdgeS005G001082P06AtanP0 q11EdgeS005G001082P06AtanP1 q11EdgeS005G001082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ec896664aa13819d : q11EdgeS005G001082P06AtanP2 = N3.frac (76120328626018289087705081615898199521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanP2_exact : (q11EdgeS005G001082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G001082P06AtanP2 = N3.frac (76120328626018289087705081615898199521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ec896664aa13819d
  have hBridge2 : q11EdgeS005G001082P06AtanP1 = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e1cebd499b8cb6f5
  have hBridge3 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge10 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8724696477586958961 : Int) * (8724696477586958961 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (76120328626018289087705081615898199521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P06AtanP1 * (q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (76120328626018289087705081615898199521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76120328626018289087705081615898199521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (76120328626018289087705081615898199521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P06AtanP1 * (q11EdgeS005G001082P06AtanDown ^ 2)) = q11EdgeS005G001082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P06AtanDown ^ 2) 1 q11EdgeS005G001082P06AtanP1 q11EdgeS005G001082P06AtanP2 q11EdgeS005G001082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_48b09933a18e947d : q11EdgeS005G001082P06AtanP3 = N3.frac (664126763036183526342374322119141501131199595789616857681) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanP3_exact : (q11EdgeS005G001082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G001082P06AtanP3 = N3.frac (664126763036183526342374322119141501131199595789616857681) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_48b09933a18e947d
  have hBridge2 : q11EdgeS005G001082P06AtanP2 = N3.frac (76120328626018289087705081615898199521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ec896664aa13819d
  have hBridge3 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge10 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76120328626018289087705081615898199521 : Int) * (8724696477586958961 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (664126763036183526342374322119141501131199595789616857681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P06AtanP2 * (q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (664126763036183526342374322119141501131199595789616857681) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (664126763036183526342374322119141501131199595789616857681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (664126763036183526342374322119141501131199595789616857681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P06AtanP2 * (q11EdgeS005G001082P06AtanDown ^ 2)) = q11EdgeS005G001082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P06AtanDown ^ 2) 2 q11EdgeS005G001082P06AtanP2 q11EdgeS005G001082P06AtanP3 q11EdgeS005G001082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d557b692a84525ad : q11EdgeS005G001082P06AtanP4 = N3.frac (5794304430133019390608761432035373191567999241885443470817524575209524629441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanP4_exact : (q11EdgeS005G001082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G001082P06AtanP4 = N3.frac (5794304430133019390608761432035373191567999241885443470817524575209524629441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d557b692a84525ad
  have hBridge2 : q11EdgeS005G001082P06AtanP3 = N3.frac (664126763036183526342374322119141501131199595789616857681) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_48b09933a18e947d
  have hBridge3 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge10 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (664126763036183526342374322119141501131199595789616857681 : Int) * (8724696477586958961 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5794304430133019390608761432035373191567999241885443470817524575209524629441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P06AtanP3 * (q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (5794304430133019390608761432035373191567999241885443470817524575209524629441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5794304430133019390608761432035373191567999241885443470817524575209524629441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5794304430133019390608761432035373191567999241885443470817524575209524629441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P06AtanP3 * (q11EdgeS005G001082P06AtanDown ^ 2)) = q11EdgeS005G001082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P06AtanDown ^ 2) 3 q11EdgeS005G001082P06AtanP3 q11EdgeS005G001082P06AtanP4 q11EdgeS005G001082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d57669207ae3db2a : q11EdgeS005G001082P06AtanP5 = N3.frac (50553547451648065826645521904717067191497923855386606283290176551846749116585572113157599370801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanP5_exact : (q11EdgeS005G001082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G001082P06AtanP5 = N3.frac (50553547451648065826645521904717067191497923855386606283290176551846749116585572113157599370801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d57669207ae3db2a
  have hBridge2 : q11EdgeS005G001082P06AtanP4 = N3.frac (5794304430133019390608761432035373191567999241885443470817524575209524629441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d557b692a84525ad
  have hBridge3 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge10 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5794304430133019390608761432035373191567999241885443470817524575209524629441 : Int) * (8724696477586958961 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (50553547451648065826645521904717067191497923855386606283290176551846749116585572113157599370801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P06AtanP4 * (q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (50553547451648065826645521904717067191497923855386606283290176551846749116585572113157599370801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50553547451648065826645521904717067191497923855386606283290176551846749116585572113157599370801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (50553547451648065826645521904717067191497923855386606283290176551846749116585572113157599370801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P06AtanP4 * (q11EdgeS005G001082P06AtanDown ^ 2)) = q11EdgeS005G001082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P06AtanDown ^ 2) 4 q11EdgeS005G001082P06AtanP4 q11EdgeS005G001082P06AtanP5 q11EdgeS005G001082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_20499122fe25f0d7 : q11EdgeS005G001082P06AtanP6 = N3.frac (441064357380919065448681824145178787459929691371594590732622704007961413551755533777394287851334460324016608697761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanP6_exact : (q11EdgeS005G001082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G001082P06AtanP6 = N3.frac (441064357380919065448681824145178787459929691371594590732622704007961413551755533777394287851334460324016608697761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_20499122fe25f0d7
  have hBridge2 : q11EdgeS005G001082P06AtanP5 = N3.frac (50553547451648065826645521904717067191497923855386606283290176551846749116585572113157599370801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d57669207ae3db2a
  have hBridge3 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2953759719 : Int) * (-2953759719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8724696477586958961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P06AtanDown ^ 2) = (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanDown) := pow_two q11EdgeS005G001082P06AtanDown
  have hBridge10 : (q11EdgeS005G001082P06AtanDown ^ 2) = N3.frac (8724696477586958961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50553547451648065826645521904717067191497923855386606283290176551846749116585572113157599370801 : Int) * (8724696477586958961 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (441064357380919065448681824145178787459929691371594590732622704007961413551755533777394287851334460324016608697761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P06AtanP5 * (q11EdgeS005G001082P06AtanDown ^ 2)) = N3.frac (441064357380919065448681824145178787459929691371594590732622704007961413551755533777394287851334460324016608697761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441064357380919065448681824145178787459929691371594590732622704007961413551755533777394287851334460324016608697761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (441064357380919065448681824145178787459929691371594590732622704007961413551755533777394287851334460324016608697761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P06AtanP5 * (q11EdgeS005G001082P06AtanDown ^ 2)) = q11EdgeS005G001082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P06AtanDown ^ 2) 5 q11EdgeS005G001082P06AtanP5 q11EdgeS005G001082P06AtanP6 q11EdgeS005G001082P06AtanP5_exact hBridge19
def q11EdgeS005G001082P06AtanSeries : QI := ⟨((-2750683060919467091696579831663481550858952583269901949806217486012975198945466195921767836038288686248955778849265677323445589371811854695690789556679 : Rat) / (5005 * 2 ^ 494)), ((-2750683060686646111530210029328160263564379435316147517398408716593568570295092382833319624084708604167635630130248844711178644959502816109767730294329 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G001082P06AtanShifted : QI := ⟨((11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513 : Rat) / (477313995361328125 * 2 ^ 494)), ((2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS005G001082P06AtanPositive : QI := ⟨((11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513 : Rat) / (477313995361328125 * 2 ^ 494)), ((2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS005G001082P06AtanValue : QI := ⟨((497971353141 : Rat) / 1099511627776), ((497971353143 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0990becc5b0c861c : q11EdgeS005G001082P06AtanSeries.lo = N3.frac (-2750683060919467091696579831663481550858952583269901949806217486012975198945466195921767836038288686248955778849265677323445589371811854695690789556679) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08ae5e1c33723675 : q11EdgeS005G001082P06AtanSeries.hi = N3.frac (-2750683060686646111530210029328160263564379435316147517398408716593568570295092382833319624084708604167635630130248844711178644959502816109767730294329) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanSeries_exact : atser q11EdgeS005G001082P06AtanRatio = q11EdgeS005G001082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082P06AtanRatio q11EdgeS005G001082P06AtanDown q11EdgeS005G001082P06AtanUp q11EdgeS005G001082P06AtanH0 q11EdgeS005G001082P06AtanP6 q11EdgeS005G001082P06AtanSeries
    q11EdgeS005G001082P06AtanDown_exact q11EdgeS005G001082P06AtanUp_exact q11EdgeS005G001082P06AtanH0_exact q11EdgeS005G001082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P06AtanDown = N3.frac (-2953759719) (274877906944) := by simp only [q11EdgeS005G001082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P06AtanUp = N3.frac (-11815038875) (1099511627776) := by simp only [q11EdgeS005G001082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P06AtanH0 = N3.frac (948074283719863425559586017965346868954947446962722843221006123317006150159968094923224703823207045861891766183223117) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dc8c9212cfdeaec6
  have hBridge7 : q11EdgeS005G001082P06AtanP6 = N3.frac (441064357380919065448681824145178787459929691371594590732622704007961413551755533777394287851334460324016608697761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_20499122fe25f0d7
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-2953759719 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-2953759719 : Int) * (948074283719863425559586017965346868954947446962722843221006123317006150159968094923224703823207045861891766183223117 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-2800383629871510066599260214181651919381895394600379628867360101706119434017779165109389527738694269463841536089770816584224123 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanH0) = N3.frac (-2800383629871510066599260214181651919381895394600379628867360101706119434017779165109389527738694269463841536089770816584224123) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G001082P06AtanDown) = N3.frac (2953759719) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2953759719) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2953759719 : Int) * (441064357380919065448681824145178787459929691371594590732622704007961413551755533777394287851334460324016608697761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1302798132318379074721441033807470710452402648945517962904311642323576278655476217407011160235962789301683947058431487289159 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G001082P06AtanDown) * q11EdgeS005G001082P06AtanP6) = N3.frac (1302798132318379074721441033807470710452402648945517962904311642323576278655476217407011160235962789301683947058431487289159) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1302798132318379074721441033807470710452402648945517962904311642323576278655476217407011160235962789301683947058431487289159 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1302798132318379074721441033807470710452402648945517962904311642323576278655476217407011160235962789301683947058431487289159 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G001082P06AtanDown) * q11EdgeS005G001082P06AtanP6) / (13 : Rat)) = N3.frac (1302798132318379074721441033807470710452402648945517962904311642323576278655476217407011160235962789301683947058431487289159) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-2800383629871510066599260214181651919381895394600379628867360101706119434017779165109389527738694269463841536089770816584224123 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1302798132318379074721441033807470710452402648945517962904311642323576278655476217407011160235962789301683947058431487289159 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-2750683060919467091696579831663481550858952583269901949806217486012975198945466195921767836038288686248955778849265677323445589371811854695690789556679 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanH0) - (((-q11EdgeS005G001082P06AtanDown) * q11EdgeS005G001082P06AtanP6) / (13 : Rat))) = N3.frac (-2750683060919467091696579831663481550858952583269901949806217486012975198945466195921767836038288686248955778849265677323445589371811854695690789556679) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-2800383629871510066599260214181651919381895394600379628867360101706119434017779165109389527738694269463841536089770816584224123 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1302798132318379074721441033807470710452402648945517962904311642323576278655476217407011160235962789301683947058431487289159 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-2750683060919467091696578828508919665707065047760305918053770437662935510896634759601803246884554121532268375450672295632097827075172619703445576904249 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanH0) + (((-q11EdgeS005G001082P06AtanDown) * q11EdgeS005G001082P06AtanP6) / (13 : Rat))) = N3.frac (-2750683060919467091696578828508919665707065047760305918053770437662935510896634759601803246884554121532268375450672295632097827075172619703445576904249) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-11815038875 : Int) * 274877906944 - (-2953759719 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G001082P06AtanUp - q11EdgeS005G001082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-2750683060919467091696578828508919665707065047760305918053770437662935510896634759601803246884554121532268375450672295632097827075172619703445576904249 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-2750683060686646111530210029328160263564379435316147517398408716593568570295092382833319624084708604167635630130248844711178644959502816109767730294329 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanH0) + (((-q11EdgeS005G001082P06AtanDown) * q11EdgeS005G001082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P06AtanUp - q11EdgeS005G001082P06AtanDown)) = N3.frac (-2750683060686646111530210029328160263564379435316147517398408716593568570295092382833319624084708604167635630130248844711178644959502816109767730294329) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G001082P06AtanSeries.lo = N3.frac (-2750683060919467091696579831663481550858952583269901949806217486012975198945466195921767836038288686248955778849265677323445589371811854695690789556679) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0990becc5b0c861c
  have hBridge53 : q11EdgeS005G001082P06AtanSeries.hi = N3.frac (-2750683060686646111530210029328160263564379435316147517398408716593568570295092382833319624084708604167635630130248844711178644959502816109767730294329) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_08ae5e1c33723675
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-2750683060919467091696579831663481550858952583269901949806217486012975198945466195921767836038288686248955778849265677323445589371811854695690789556679 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-2750683060919467091696579831663481550858952583269901949806217486012975198945466195921767836038288686248955778849265677323445589371811854695690789556679 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanH0) - (((-q11EdgeS005G001082P06AtanDown) * q11EdgeS005G001082P06AtanP6) / (13 : Rat))) = q11EdgeS005G001082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-2750683060686646111530210029328160263564379435316147517398408716593568570295092382833319624084708604167635630130248844711178644959502816109767730294329 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-2750683060686646111530210029328160263564379435316147517398408716593568570295092382833319624084708604167635630130248844711178644959502816109767730294329 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G001082P06AtanDown * q11EdgeS005G001082P06AtanH0) + (((-q11EdgeS005G001082P06AtanDown) * q11EdgeS005G001082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P06AtanUp - q11EdgeS005G001082P06AtanDown)) = q11EdgeS005G001082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cfe0856eb9b31c8d : q11EdgeS005G001082P06AtanShifted.lo = N3.frac (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1639e534900007c4 : q11EdgeS005G001082P06AtanShifted.hi = N3.frac (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanShifted_exact : atanS q11EdgeS005G001082P06AtanReduced = q11EdgeS005G001082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082P06AtanReduced q11EdgeS005G001082P06AtanRatio q11EdgeS005G001082P06AtanIndex q11EdgeS005G001082P06AtanSeries q11EdgeS005G001082P06AtanShifted
    q11EdgeS005G001082P06AtanIndex_exact q11EdgeS005G001082P06AtanRatio_exact q11EdgeS005G001082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P06AtanSeries.lo = N3.frac (-2750683060919467091696579831663481550858952583269901949806217486012975198945466195921767836038288686248955778849265677323445589371811854695690789556679) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0990becc5b0c861c
  have hBridge9 : q11EdgeS005G001082P06AtanSeries.hi = N3.frac (-2750683060686646111530210029328160263564379435316147517398408716593568570295092382833319624084708604167635630130248844711178644959502816109767730294329) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_08ae5e1c33723675
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-2750683060919467091696579831663481550858952583269901949806217486012975198945466195921767836038288686248955778849265677323445589371811854695690789556679 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G001082P06AtanSeries.lo) = N3.frac (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-2750683060686646111530210029328160263564379435316147517398408716593568570295092382833319624084708604167635630130248844711178644959502816109767730294329 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G001082P06AtanSeries.hi) = N3.frac (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082P06AtanShifted.lo = N3.frac (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cfe0856eb9b31c8d
  have hBridge21 : q11EdgeS005G001082P06AtanShifted.hi = N3.frac (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1639e534900007c4
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G001082P06AtanSeries.lo) = q11EdgeS005G001082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G001082P06AtanSeries.hi) = q11EdgeS005G001082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_311be37de284560e : q11EdgeS005G001082P06AtanPositive.lo = N3.frac (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f4dd3358e2ea838 : q11EdgeS005G001082P06AtanPositive.hi = N3.frac (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P06AtanPositive_exact : atanP q11EdgeS005G001082P06AtanMagnitude = q11EdgeS005G001082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082P06AtanMagnitude q11EdgeS005G001082P06AtanReduced q11EdgeS005G001082P06AtanShifted q11EdgeS005G001082P06AtanPositive
    q11EdgeS005G001082P06AtanReduced_exact q11EdgeS005G001082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P06AtanMagnitude = N3.frac (4027454690450054090241) (8276051446850000000000) := by simp only [q11EdgeS005G001082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (4027454690450054090241 : Int) * 1 ≤ (1 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G001082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P06AtanShifted.lo = N3.frac (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cfe0856eb9b31c8d
  have hBridge10 : q11EdgeS005G001082P06AtanShifted.hi = N3.frac (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1639e534900007c4
  have hBridge11 : q11EdgeS005G001082P06AtanPositive.lo = N3.frac (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_311be37de284560e
  have hBridge12 : q11EdgeS005G001082P06AtanPositive.hi = N3.frac (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f4dd3358e2ea838
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G001082P06AtanShifted.lo = q11EdgeS005G001082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G001082P06AtanShifted.hi = q11EdgeS005G001082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G001082P06AtanValue_exact : atanI q11EdgeS005G001082P06AtanArgument = q11EdgeS005G001082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082P06AtanArgument q11EdgeS005G001082P06AtanMagnitude q11EdgeS005G001082P06AtanPositive q11EdgeS005G001082P06AtanValue
    q11EdgeS005G001082P06AtanMagnitude_exact q11EdgeS005G001082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P06AtanArgument = N3.frac (4027454690450054090241) (8276051446850000000000) := by simp only [q11EdgeS005G001082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8276051446850000000000 ≤ (4027454690450054090241 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P06AtanPositive.lo = N3.frac (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_311be37de284560e
  have hBridge10 : q11EdgeS005G001082P06AtanPositive.hi = N3.frac (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f4dd3358e2ea838
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (497971353141 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20261995589198629327098515254467450250212041518344013232857711408933556861422021199178810141429045660818696509864280325396220970870216698693966741809437655615131353088 rfl
  have hInt13 : (11056726315808661239281807545866873815938034335053493636118741477679739731916992000792345179664950462349298236678087576253961494215996785414945529918848774299303329513 : Int) * 1099511627776 < ((497971353141 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4151053620694403669877881831649420625212542394215643970345539501886733064816927126918271180184668894892137537421094905215837026434217469990380650190562344384868646911 rfl
  have hBridge14 : (rdn q11EdgeS005G001082P06AtanPositive.lo) = N3.frac (497971353141) 1099511627776 := root129_rdn_cert (497971353141 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((497971353143 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4052399123208233198244676595263442148014232464928619044550560908937054817763462338206537736444583815271436510427678245056328858360456716461385548568439564185062342655 rfl
  have hInt17 : (2211345263166172955643348035228108979056994462634925779385127172306470410749651954185246135070306594027804438750983517450956280846067477939542484137154248566156129131 : Int) * 1099511627776 ≤ (497971353143 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 830210718770373401150602821959932027070684317583312396090089273227003167484327327012878527878159095870730299029396801066082741100430117275483929831560435814937657344 rfl
  have hBridge18 : (rup q11EdgeS005G001082P06AtanPositive.hi) = N3.frac (497971353143) 1099511627776 := root129_rup_cert (497971353143 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082P06AtanValue.lo = N3.frac (497971353141) (1099511627776) := by simp only [q11EdgeS005G001082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082P06AtanValue.hi = N3.frac (497971353143) (1099511627776) := by simp only [q11EdgeS005G001082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (497971353141 : Int) * 1099511627776 = (497971353141 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082P06AtanPositive.lo) = q11EdgeS005G001082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (497971353143 : Int) * 1099511627776 = (497971353143 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082P06AtanPositive.hi) = q11EdgeS005G001082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082P06 : EV := ⟨⟨((17533086275 : Rat) / 274877906944), ((17533086285 : Rat) / 274877906944)⟩, ⟨((104390712257 : Rat) / 549755813888), ((208781424585 : Rat) / 1099511627776)⟩, ⟨((497971353141 : Rat) / 1099511627776), ((497971353143 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G001082P06AtU_exact : edge q11EdgeS005G001082P06U q11EdgeS005G001082Y = q11EdgeS005G001082P06 := by
  refine q11Edge082_exact q11EdgeS005G001082P06U q11EdgeS005G001082Y q11EdgeS005G001082P06LogArgument q11EdgeS005G001082P06AtanArgument q11EdgeS005G001082P06LogValue q11EdgeS005G001082P06AtanValue q11EdgeS005G001082P06
    q11EdgeS005G001082P06LogArgument_exact q11EdgeS005G001082P06AtanArgument_exact q11EdgeS005G001082P06LogValue_exact q11EdgeS005G001082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P06U = N3.frac (4027454690450054090241) (7612193800686790045000) := by simp only [q11EdgeS005G001082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (7612193800686790045000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 7612193800686790045000 ≤ (4027454690450054090241 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082P06LogValue.lo = N3.frac (104390712257) (274877906944) := by simp only [q11EdgeS005G001082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082P06LogValue.hi = N3.frac (208781424585) (549755813888) := by simp only [q11EdgeS005G001082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (104390712257 : Int) * (549755813888 : Int) = (104390712257 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.lo) = N3.frac (104390712257) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (208781424585 : Int) * (1099511627776 : Int) = (208781424585 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.hi) = N3.frac (208781424585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082P06AtanValue.lo = N3.frac (497971353141) (1099511627776) := by simp only [q11EdgeS005G001082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082P06AtanValue.hi = N3.frac (497971353143) (1099511627776) := by simp only [q11EdgeS005G001082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((104390712257 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-445365101631 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.lo) - (1 : Rat)) = N3.frac (-445365101631) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4027454690450054090241 : Int) * (-445365101631 : Int) * (4184847798369754314559151144960000 : Int) = (-1793687767526535985029630210283071 : Int) * 7612193800686790045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1793687767526535985029630210283071) (4184847798369754314559151144960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (497971353141 : Int) * (13077649369905482232997347328 : Int) = (6439432090081914596962265625 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082P06AtanValue.lo) = N3.frac (6439432090081914596962265625) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1793687767526535985029630210283071 : Int) * 13077649369905482232997347328 + (6439432090081914596962265625 : Int) * 4184847798369754314559151144960000) * (4184847798369754314559151144960000 : Int) = (266930501299676685998294789716929 : Int) * 4184847798369754314559151144960000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P06AtanValue.lo)) = N3.frac (266930501299676685998294789716929) (4184847798369754314559151144960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((208781424585 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-890730203191 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.hi) - (1 : Rat)) = N3.frac (-890730203191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4027454690450054090241 : Int) * (-890730203191 : Int) * (8369695596739508629118302289920000 : Int) = (-3587375534767122687037306580159031 : Int) * 7612193800686790045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.hi) - (1 : Rat))) = N3.frac (-3587375534767122687037306580159031) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (497971353143 : Int) * (13077649369905482232997347328 : Int) = (6439432090107777257733671875 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082P06AtanValue.hi) = N3.frac (6439432090107777257733671875) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3587375534767122687037306580159031 : Int) * 13077649369905482232997347328 + (6439432090107777257733671875 : Int) * 8369695596739508629118302289920000) * (8369695596739508629118302289920000 : Int) = (533861002901854757912243419840969 : Int) * 8369695596739508629118302289920000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P06AtanValue.hi)) = N3.frac (533861002901854757912243419840969) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4184847798369754314559151144960000 : Nat) := by decide +kernel
  have hInt79 : (70132345100 : Int) * 4184847798369754314559151144960000 ≤ (266930501299676685998294789716929 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (266930501299676685998294789716929 : Int) * 1099511627776 < ((70132345100 : Int)+1) * 4184847798369754314559151144960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P06AtanValue.lo))) = N3.frac (70132345100) 1099511627776 := root129_rdn_cert (70132345100 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8369695596739508629118302289920000 : Nat) := by decide +kernel
  have hInt83 : ((70132345140 : Int)-1) * 8369695596739508629118302289920000 < (533861002901854757912243419840969 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (533861002901854757912243419840969 : Int) * 1099511627776 ≤ (70132345140 : Int) * 8369695596739508629118302289920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P06AtanValue.hi))) = N3.frac (70132345140) 1099511627776 := root129_rup_cert (70132345140 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082P06.g.lo = N3.frac (17533086275) (274877906944) := by simp only [q11EdgeS005G001082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (70132345100 : Int) * 274877906944 = (17533086275 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P06AtanValue.lo))) = q11EdgeS005G001082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082P06.g.hi = N3.frac (17533086285) (274877906944) := by simp only [q11EdgeS005G001082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (70132345140 : Int) * 274877906944 = (17533086285 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P06AtanValue.hi))) = q11EdgeS005G001082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082P06.l.lo = N3.frac (104390712257) (549755813888) := by simp only [q11EdgeS005G001082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (104390712257 : Int) * 549755813888 = (104390712257 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.lo) = q11EdgeS005G001082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082P06.l.hi = N3.frac (208781424585) (1099511627776) := by simp only [q11EdgeS005G001082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (208781424585 : Int) * 1099511627776 = (208781424585 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P06LogValue.hi) = q11EdgeS005G001082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082P06.a.lo = N3.frac (497971353141) (1099511627776) := by simp only [q11EdgeS005G001082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (497971353141 : Int) * 1099511627776 = (497971353141 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082P06AtanValue.lo = q11EdgeS005G001082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082P06.a.hi = N3.frac (497971353143) (1099511627776) := by simp only [q11EdgeS005G001082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (497971353143 : Int) * 1099511627776 = (497971353143 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082P06AtanValue.hi = q11EdgeS005G001082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082P06_exact : edge (q11EdgeS005G001082X - pinnedEdge 6) q11EdgeS005G001082Y = q11EdgeS005G001082P06 := by
  rw [q11EdgeS005G001082P06U_exact]
  exact q11EdgeS005G001082P06AtU_exact

end Li2Lean.P0.Q11Data
end
