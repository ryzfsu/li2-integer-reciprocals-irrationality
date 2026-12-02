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

def q11EdgeS005G001082E2U : Rat := ((-3584739110236735954759 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082E2LogArgument : Rat := ((81343382039368843746514099761255655294748081 : Rat) / 57945494459214397845373122565911102025000000)
def q11EdgeS005G001082E2AtanArgument : Rat := ((-3584739110236735954759 : Rat) / 8276051446850000000000)
theorem q11EdgeS005G001082E2U_exact : q11EdgeS005G001082X - 2 = q11EdgeS005G001082E2U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 1 - (2 : Int) * 7612193800686790045000) * (7612193800686790045000 : Int) = (-3584739110236735954759 : Int) * 7612193800686790045000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X - (2 : Rat)) = N3.frac (-3584739110236735954759) (7612193800686790045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082E2U = N3.frac (-3584739110236735954759) (7612193800686790045000) := by simp only [q11EdgeS005G001082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3584739110236735954759 : Int) * 7612193800686790045000 = (-3584739110236735954759 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X - (2 : Rat)) = q11EdgeS005G001082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082E2LogArgument_exact : q11EdgeS005G001082E2U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082E2LogArgument := by
  have hBridge1 : q11EdgeS005G001082E2U = N3.frac (-3584739110236735954759) (7612193800686790045000) := by simp only [q11EdgeS005G001082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3584739110236735954759 : Int) * (-3584739110236735954759 : Int) * (57945494459214397845373122565911102025000000 : Int) = (12850354488460865371591599761255655294748081 : Int) * 7612193800686790045000 * 7612193800686790045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E2U * q11EdgeS005G001082E2U) = N3.frac (12850354488460865371591599761255655294748081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2U ^ 2) = (q11EdgeS005G001082E2U * q11EdgeS005G001082E2U) := pow_two q11EdgeS005G001082E2U
  have hBridge8 : (q11EdgeS005G001082E2U ^ 2) = N3.frac (12850354488460865371591599761255655294748081) (57945494459214397845373122565911102025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((12850354488460865371591599761255655294748081 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 57945494459214397845373122565911102025000000) * (57945494459214397845373122565911102025000000 : Int) = (81343382039368843746514099761255655294748081 : Int) * 57945494459214397845373122565911102025000000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082E2U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (81343382039368843746514099761255655294748081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082E2LogArgument = N3.frac (81343382039368843746514099761255655294748081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (81343382039368843746514099761255655294748081 : Int) * 57945494459214397845373122565911102025000000 = (81343382039368843746514099761255655294748081 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082E2U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082E2AtanArgument_exact : q11EdgeS005G001082E2U / q11EdgeS005G001082Y = q11EdgeS005G001082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G001082E2U = N3.frac (-3584739110236735954759) (7612193800686790045000) := by simp only [q11EdgeS005G001082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3584739110236735954759 : Int) * 1522438760137358009 * (8276051446850000000000 : Int) = (-3584739110236735954759 : Int) * 7612193800686790045000 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E2U / q11EdgeS005G001082Y) = N3.frac (-3584739110236735954759) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082E2AtanArgument = N3.frac (-3584739110236735954759) (8276051446850000000000) := by simp only [q11EdgeS005G001082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3584739110236735954759 : Int) * 8276051446850000000000 = (-3584739110236735954759 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082E2U / q11EdgeS005G001082Y) = q11EdgeS005G001082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082E2LogK : Int := 1
def q11EdgeS005G001082E2LogDown : Rat := ((385871219279 : Rat) / 549755813888)
def q11EdgeS005G001082E2LogUp : Rat := ((771742438559 : Rat) / 1099511627776)
def q11EdgeS005G001082E2LogY : Rat := ((-163884594609 : Rat) / 935627033167)
theorem q11EdgeS005G001082E2LogK_exact : logRed q11EdgeS005G001082E2LogArgument = q11EdgeS005G001082E2LogK := by
  have hBridge1 : q11EdgeS005G001082E2LogArgument = N3.frac (81343382039368843746514099761255655294748081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57945494459214397845373122565911102025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (20523059134562489181089714703644060238986321 : Int) * 81343382039368843746514099761255655294748081 + (-28810092232007995520861276460573030822788580 : Int) * 57945494459214397845373122565911102025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082E2LogArgument.num = (81343382039368843746514099761255655294748081 : Int) ∧ q11EdgeS005G001082E2LogArgument.den = (57945494459214397845373122565911102025000000 : Nat) := N3.canonical hInt2 (20523059134562489181089714703644060238986321) (-28810092232007995520861276460573030822788580) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 81343382039368843746514099761255655294748081 := by decide +kernel
  have hInt6 : (81343382039368843746514099761255655294748081 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 81343382039368843746514099761255655294748081 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (81343382039368843746514099761255655294748081 : Int) * 1 * (57945494459214397845373122565911102025000000 : Int) = (81343382039368843746514099761255655294748081 : Int) * 57945494459214397845373122565911102025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082E2LogArgument / pow2z (0 : Int)) = N3.frac (81343382039368843746514099761255655294748081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4 : Int) * 57945494459214397845373122565911102025000000 < (81343382039368843746514099761255655294748081 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G001082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 145 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 81343382039368843746514099761255655294748081 : Int) - (Nat.log2 57945494459214397845373122565911102025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G001082E2LogArgument (0) he hBridge42
theorem q11EdgeS005G001082E2LogDown_exact : rdn (q11EdgeS005G001082E2LogArgument / pow2z q11EdgeS005G001082E2LogK) = q11EdgeS005G001082E2LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G001082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E2LogArgument = N3.frac (81343382039368843746514099761255655294748081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115890988918428795690746245131822204050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (81343382039368843746514099761255655294748081 : Int) * 1 * (115890988918428795690746245131822204050000000 : Int) = (81343382039368843746514099761255655294748081 : Int) * 57945494459214397845373122565911102025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E2LogArgument / pow2z q11EdgeS005G001082E2LogK) = N3.frac (81343382039368843746514099761255655294748081) (115890988918428795690746245131822204050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (115890988918428795690746245131822204050000000 : Nat) := by decide +kernel
  have hInt17 : (771742438558 : Int) * 115890988918428795690746245131822204050000000 ≤ (81343382039368843746514099761255655294748081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (81343382039368843746514099761255655294748081 : Int) * 1099511627776 < ((771742438558 : Int)+1) * 115890988918428795690746245131822204050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082E2LogArgument / pow2z q11EdgeS005G001082E2LogK)) = N3.frac (771742438558) 1099511627776 := root129_rdn_cert (771742438558 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082E2LogDown = N3.frac (385871219279) (549755813888) := by simp only [q11EdgeS005G001082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (771742438558 : Int) * 549755813888 = (385871219279 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082E2LogArgument / pow2z q11EdgeS005G001082E2LogK)) = q11EdgeS005G001082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082E2LogUp_exact : rup (q11EdgeS005G001082E2LogArgument / pow2z q11EdgeS005G001082E2LogK) = q11EdgeS005G001082E2LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G001082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E2LogArgument = N3.frac (81343382039368843746514099761255655294748081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115890988918428795690746245131822204050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (81343382039368843746514099761255655294748081 : Int) * 1 * (115890988918428795690746245131822204050000000 : Int) = (81343382039368843746514099761255655294748081 : Int) * 57945494459214397845373122565911102025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E2LogArgument / pow2z q11EdgeS005G001082E2LogK) = N3.frac (81343382039368843746514099761255655294748081) (115890988918428795690746245131822204050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (115890988918428795690746245131822204050000000 : Nat) := by decide +kernel
  have hInt17 : ((771742438559 : Int)-1) * 115890988918428795690746245131822204050000000 < (81343382039368843746514099761255655294748081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (81343382039368843746514099761255655294748081 : Int) * 1099511627776 ≤ (771742438559 : Int) * 115890988918428795690746245131822204050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082E2LogArgument / pow2z q11EdgeS005G001082E2LogK)) = N3.frac (771742438559) 1099511627776 := root129_rup_cert (771742438559 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082E2LogUp = N3.frac (771742438559) (1099511627776) := by simp only [q11EdgeS005G001082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (771742438559 : Int) * 1099511627776 = (771742438559 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082E2LogArgument / pow2z q11EdgeS005G001082E2LogK)) = q11EdgeS005G001082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082E2LogY_exact : logCoordinate q11EdgeS005G001082E2LogDown = q11EdgeS005G001082E2LogY := by
  have hBridge1 : q11EdgeS005G001082E2LogDown = N3.frac (385871219279) (549755813888) := by simp only [q11EdgeS005G001082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((385871219279 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-163884594609 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082E2LogDown - (1 : Rat)) = N3.frac (-163884594609) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((385871219279 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (935627033167 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082E2LogDown + (1 : Rat)) = N3.frac (935627033167) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-163884594609 : Int) * 549755813888 * (935627033167 : Int) = (-163884594609 : Int) * 549755813888 * (935627033167 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082E2LogDown - (1 : Rat)) / (q11EdgeS005G001082E2LogDown + (1 : Rat))) = N3.frac (-163884594609) (935627033167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082E2LogDown = ((q11EdgeS005G001082E2LogDown - (1 : Rat)) / (q11EdgeS005G001082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082E2LogDown = N3.frac (-163884594609) (935627033167) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-163884594609 : Int) * 935627033167 = (-163884594609 : Int) * 935627033167 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082E2LogDown = q11EdgeS005G001082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082E2LogH0 : Rat := ((199981615381296918336895353177182015952965718111988035034888650086277769365014894536139180409504744062850808709602466617228 : Rat) / 197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865)
def q11EdgeS005G001082E2LogH1 : Rat := ((230346232259335726478219632540133895045360123437832811711970503515402765895298669700685275378190369 : Rat) / 678272291318879334559751789955513074927736505806309623165972681459072653705211184360315733616132355)
def q11EdgeS005G001082E2LogH2 : Rat := ((52814097353112126801547108257899491678413152364741891786563110334487253088 : Rat) / 258271983632705040953423832338707961765990879152092776139151223639601212065)
def q11EdgeS005G001082E2LogH3 : Rat := ((8635741327416499648229799248799805200373997577335 : Rat) / 59006760308489912756668610928261633203028954248717)
def q11EdgeS005G001082E2LogH4 : Rat := ((9871100840273114145314708 : Rat) / 86664396574095369286939011)
def q11EdgeS005G001082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082E2LogP1 : Rat := ((26858160350156271862881 : Rat) / 875397945192882518049889)
def q11EdgeS005G001082E2LogP2 : Rat := ((721360777394706472002926642831828298065620161 : Rat) / 766321562447920944891800141925475755883492912321)
def q11EdgeS005G001082E2LogP3 : Rat := ((19374423429580410058730146576672507130873338239668662541340021143841 : Rat) / 670836321123909197281620343736903796794781504291150067893899282180782369)
def q11EdgeS005G001082E2LogP4 : Rat := ((520361371163495263817713017735335396580325351568406002440517026901204941682537961529665921 : Rat) / 587248737072622800484633584377067597340031606758709630446729594336859440437412280831442193607041)
def q11EdgeS005G001082E2LogP5 : Rat := ((13975949146736339702924720279918046511671765001837318767092563706522947760108654252706191761904673555820250578401 : Rat) / 514076337750489330432577930707172904792943279313765445219679087634170325686929493573118070424769594083514390206099668449)
def q11EdgeS005G001082E2LogP6 : Rat := ((375368283228674338521914111483651066231487043889254102487082755513823448986252080559539945478125083298821024757182513498220942012233281 : Rat) / 450021369739060621100284273793415380327403108135718598349748685271474824757704797296154429879251635798892831856435264376855429727400380941252161)
theorem q11EdgeS005G001082E2LogH6_exact : hsum (q11EdgeS005G001082E2LogY ^ 2) 6 0 = q11EdgeS005G001082E2LogH6 := by
  have hBridge1 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge8 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082E2LogH5_exact : hsum (q11EdgeS005G001082E2LogY ^ 2) 5 1 = q11EdgeS005G001082E2LogH5 := by
  have hBridge1 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge8 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26858160350156271862881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 875397945192882518049889 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH6)) = q11EdgeS005G001082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082E2LogY ^ 2) 5 0 q11EdgeS005G001082E2LogH6 q11EdgeS005G001082E2LogH5 q11EdgeS005G001082E2LogH6_exact hBridge32
theorem q11EdgeS005G001082E2LogH4_exact : hsum (q11EdgeS005G001082E2LogY ^ 2) 4 2 = q11EdgeS005G001082E2LogH4 := by
  have hBridge1 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge8 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E2LogH4 = N3.frac (9871100840273114145314708) (86664396574095369286939011) := by simp only [q11EdgeS005G001082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9629377397121707698548779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26858160350156271862881 : Int) * (1 : Int) * (9629377397121707698548779 : Int) = (26858160350156271862881 : Int) * 875397945192882518049889 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH5) = N3.frac (26858160350156271862881) (9629377397121707698548779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9629377397121707698548779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (86664396574095369286939011 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9629377397121707698548779 + (26858160350156271862881 : Int) * 9) * (86664396574095369286939011 : Int) = (9871100840273114145314708 : Int) * 9 * 9629377397121707698548779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH5)) = N3.frac (9871100840273114145314708) (86664396574095369286939011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86664396574095369286939011 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (86664396574095369286939011 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9871100840273114145314708 : Int) * 86664396574095369286939011 = (9871100840273114145314708 : Int) * 86664396574095369286939011 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH5)) = q11EdgeS005G001082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082E2LogY ^ 2) 4 1 q11EdgeS005G001082E2LogH5 q11EdgeS005G001082E2LogH4 q11EdgeS005G001082E2LogH5_exact hBridge32
theorem q11EdgeS005G001082E2LogH3_exact : hsum (q11EdgeS005G001082E2LogY ^ 2) 3 3 = q11EdgeS005G001082E2LogH3 := by
  have hBridge1 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge8 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E2LogH3 = N3.frac (8635741327416499648229799248799805200373997577335) (59006760308489912756668610928261633203028954248717) := by simp only [q11EdgeS005G001082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082E2LogH4 = N3.frac (9871100840273114145314708) (86664396574095369286939011) := by simp only [q11EdgeS005G001082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (86664396574095369286939011 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8429537186927130393809801561180233314718422035531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26858160350156271862881 : Int) * (9871100840273114145314708 : Int) * (8429537186927130393809801561180233314718422035531 : Int) = (29457734355624179202856812517081697950796505972 : Int) * 875397945192882518049889 * 86664396574095369286939011 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH4) = N3.frac (29457734355624179202856812517081697950796505972) (8429537186927130393809801561180233314718422035531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8429537186927130393809801561180233314718422035531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (59006760308489912756668610928261633203028954248717 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8429537186927130393809801561180233314718422035531 + (29457734355624179202856812517081697950796505972 : Int) * 7) * (59006760308489912756668610928261633203028954248717 : Int) = (8635741327416499648229799248799805200373997577335 : Int) * 7 * 8429537186927130393809801561180233314718422035531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH4)) = N3.frac (8635741327416499648229799248799805200373997577335) (59006760308489912756668610928261633203028954248717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59006760308489912756668610928261633203028954248717 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59006760308489912756668610928261633203028954248717 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8635741327416499648229799248799805200373997577335 : Int) * 59006760308489912756668610928261633203028954248717 = (8635741327416499648229799248799805200373997577335 : Int) * 59006760308489912756668610928261633203028954248717 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH4)) = q11EdgeS005G001082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082E2LogY ^ 2) 3 2 q11EdgeS005G001082E2LogH4 q11EdgeS005G001082E2LogH3 q11EdgeS005G001082E2LogH4_exact hBridge32
theorem q11EdgeS005G001082E2LogH2_exact : hsum (q11EdgeS005G001082E2LogY ^ 2) 2 4 = q11EdgeS005G001082E2LogH2 := by
  have hBridge1 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge8 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E2LogH2 = N3.frac (52814097353112126801547108257899491678413152364741891786563110334487253088) (258271983632705040953423832338707961765990879152092776139151223639601212065) := by simp only [q11EdgeS005G001082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082E2LogH3 = N3.frac (8635741327416499648229799248799805200373997577335) (59006760308489912756668610928261633203028954248717) := by simp only [q11EdgeS005G001082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59006760308489912756668610928261633203028954248717 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51654396726541008190684766467741592353198175830418555227830244727920242413 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26858160350156271862881 : Int) * (8635741327416499648229799248799805200373997577335 : Int) * (51654396726541008190684766467741592353198175830418555227830244727920242413 : Int) = (231940125314223722172468358031579865042995306864667311746573121313402135 : Int) * 875397945192882518049889 * 59006760308489912756668610928261633203028954248717 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH3) = N3.frac (231940125314223722172468358031579865042995306864667311746573121313402135) (51654396726541008190684766467741592353198175830418555227830244727920242413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51654396726541008190684766467741592353198175830418555227830244727920242413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (258271983632705040953423832338707961765990879152092776139151223639601212065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51654396726541008190684766467741592353198175830418555227830244727920242413 + (231940125314223722172468358031579865042995306864667311746573121313402135 : Int) * 5) * (258271983632705040953423832338707961765990879152092776139151223639601212065 : Int) = (52814097353112126801547108257899491678413152364741891786563110334487253088 : Int) * 5 * 51654396726541008190684766467741592353198175830418555227830244727920242413 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH3)) = N3.frac (52814097353112126801547108257899491678413152364741891786563110334487253088) (258271983632705040953423832338707961765990879152092776139151223639601212065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258271983632705040953423832338707961765990879152092776139151223639601212065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (258271983632705040953423832338707961765990879152092776139151223639601212065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52814097353112126801547108257899491678413152364741891786563110334487253088 : Int) * 258271983632705040953423832338707961765990879152092776139151223639601212065 = (52814097353112126801547108257899491678413152364741891786563110334487253088 : Int) * 258271983632705040953423832338707961765990879152092776139151223639601212065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH3)) = q11EdgeS005G001082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082E2LogY ^ 2) 2 3 q11EdgeS005G001082E2LogH3 q11EdgeS005G001082E2LogH2 q11EdgeS005G001082E2LogH3_exact hBridge32
theorem q11EdgeS005G001082E2LogH1_exact : hsum (q11EdgeS005G001082E2LogY ^ 2) 1 5 = q11EdgeS005G001082E2LogH1 := by
  have hBridge1 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge8 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E2LogH1 = N3.frac (230346232259335726478219632540133895045360123437832811711970503515402765895298669700685275378190369) (678272291318879334559751789955513074927736505806309623165972681459072653705211184360315733616132355) := by simp only [q11EdgeS005G001082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082E2LogH2 = N3.frac (52814097353112126801547108257899491678413152364741891786563110334487253088) (258271983632705040953423832338707961765990879152092776139151223639601212065) := by simp only [q11EdgeS005G001082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (258271983632705040953423832338707961765990879152092776139151223639601212065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (226090763772959778186583929985171024975912168602103207721990893819690884568403728120105244538710785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26858160350156271862881 : Int) * (52814097353112126801547108257899491678413152364741891786563110334487253088 : Int) * (226090763772959778186583929985171024975912168602103207721990893819690884568403728120105244538710785 : Int) = (1418489495458649430545234184987623356482651611909867996659869898570627108964980526860010279826528 : Int) * 875397945192882518049889 * 258271983632705040953423832338707961765990879152092776139151223639601212065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH2) = N3.frac (1418489495458649430545234184987623356482651611909867996659869898570627108964980526860010279826528) (226090763772959778186583929985171024975912168602103207721990893819690884568403728120105244538710785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (226090763772959778186583929985171024975912168602103207721990893819690884568403728120105244538710785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (678272291318879334559751789955513074927736505806309623165972681459072653705211184360315733616132355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 226090763772959778186583929985171024975912168602103207721990893819690884568403728120105244538710785 + (1418489495458649430545234184987623356482651611909867996659869898570627108964980526860010279826528 : Int) * 3) * (678272291318879334559751789955513074927736505806309623165972681459072653705211184360315733616132355 : Int) = (230346232259335726478219632540133895045360123437832811711970503515402765895298669700685275378190369 : Int) * 3 * 226090763772959778186583929985171024975912168602103207721990893819690884568403728120105244538710785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH2)) = N3.frac (230346232259335726478219632540133895045360123437832811711970503515402765895298669700685275378190369) (678272291318879334559751789955513074927736505806309623165972681459072653705211184360315733616132355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (678272291318879334559751789955513074927736505806309623165972681459072653705211184360315733616132355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (678272291318879334559751789955513074927736505806309623165972681459072653705211184360315733616132355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (230346232259335726478219632540133895045360123437832811711970503515402765895298669700685275378190369 : Int) * 678272291318879334559751789955513074927736505806309623165972681459072653705211184360315733616132355 = (230346232259335726478219632540133895045360123437832811711970503515402765895298669700685275378190369 : Int) * 678272291318879334559751789955513074927736505806309623165972681459072653705211184360315733616132355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH2)) = q11EdgeS005G001082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082E2LogY ^ 2) 1 4 q11EdgeS005G001082E2LogH2 q11EdgeS005G001082E2LogH1 q11EdgeS005G001082E2LogH2_exact hBridge32
theorem q11EdgeS005G001082E2LogH0_exact : hsum (q11EdgeS005G001082E2LogY ^ 2) 0 6 = q11EdgeS005G001082E2LogH0 := by
  have hBridge1 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge8 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082E2LogH0 = N3.frac (199981615381296918336895353177182015952965718111988035034888650086277769365014894536139180409504744062850808709602466617228) (197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865) := by simp only [q11EdgeS005G001082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082E2LogH1 = N3.frac (230346232259335726478219632540133895045360123437832811711970503515402765895298669700685275378190369) (678272291318879334559751789955513074927736505806309623165972681459072653705211184360315733616132355) := by simp only [q11EdgeS005G001082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (678272291318879334559751789955513074927736505806309623165972681459072653705211184360315733616132355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26858160350156271862881 : Int) * (230346232259335726478219632540133895045360123437832811711970503515402765895298669700685275378190369 : Int) * (197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 : Int) = (2062225347358526120352849854920447607682555576188338625312201347122193975547039510488723295968450340697768480254094264363 : Int) * 875397945192882518049889 * 678272291318879334559751789955513074927736505806309623165972681459072653705211184360315733616132355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH1) = N3.frac (2062225347358526120352849854920447607682555576188338625312201347122193975547039510488723295968450340697768480254094264363) (197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 + (2062225347358526120352849854920447607682555576188338625312201347122193975547039510488723295968450340697768480254094264363 : Int) * 1) * (197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 : Int) = (199981615381296918336895353177182015952965718111988035034888650086277769365014894536139180409504744062850808709602466617228 : Int) * 1 * 197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH1)) = N3.frac (199981615381296918336895353177182015952965718111988035034888650086277769365014894536139180409504744062850808709602466617228) (197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (199981615381296918336895353177182015952965718111988035034888650086277769365014894536139180409504744062850808709602466617228 : Int) * 197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 = (199981615381296918336895353177182015952965718111988035034888650086277769365014894536139180409504744062850808709602466617228 : Int) * 197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082E2LogY ^ 2) * q11EdgeS005G001082E2LogH1)) = q11EdgeS005G001082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082E2LogY ^ 2) 0 5 q11EdgeS005G001082E2LogH1 q11EdgeS005G001082E2LogH0 q11EdgeS005G001082E2LogH1_exact hBridge32
theorem q11EdgeS005G001082E2LogP0_exact : (q11EdgeS005G001082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082E2LogP0 := by
  have hBridge1 : q11EdgeS005G001082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082E2LogP1_exact : (q11EdgeS005G001082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082E2LogP1 := by
  have hBridge1 : q11EdgeS005G001082E2LogP1 = N3.frac (26858160350156271862881) (875397945192882518049889) := by simp only [q11EdgeS005G001082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge10 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (26858160350156271862881 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 1 * 875397945192882518049889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E2LogP0 * (q11EdgeS005G001082E2LogY ^ 2)) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26858160350156271862881 : Int) * 875397945192882518049889 = (26858160350156271862881 : Int) * 875397945192882518049889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082E2LogP0 * (q11EdgeS005G001082E2LogY ^ 2)) = q11EdgeS005G001082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E2LogY ^ 2) 0 q11EdgeS005G001082E2LogP0 q11EdgeS005G001082E2LogP1 q11EdgeS005G001082E2LogP0_exact hBridge19
theorem q11EdgeS005G001082E2LogP2_exact : (q11EdgeS005G001082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082E2LogP2 := by
  have hBridge1 : q11EdgeS005G001082E2LogP2 = N3.frac (721360777394706472002926642831828298065620161) (766321562447920944891800141925475755883492912321) := by simp only [q11EdgeS005G001082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E2LogP1 = N3.frac (26858160350156271862881) (875397945192882518049889) := by simp only [q11EdgeS005G001082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge10 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge9.trans hBridge8
  have hInt11 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (766321562447920944891800141925475755883492912321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26858160350156271862881 : Int) * (26858160350156271862881 : Int) * (766321562447920944891800141925475755883492912321 : Int) = (721360777394706472002926642831828298065620161 : Int) * 875397945192882518049889 * 875397945192882518049889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E2LogP1 * (q11EdgeS005G001082E2LogY ^ 2)) = N3.frac (721360777394706472002926642831828298065620161) (766321562447920944891800141925475755883492912321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (766321562447920944891800141925475755883492912321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (766321562447920944891800141925475755883492912321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (721360777394706472002926642831828298065620161 : Int) * 766321562447920944891800141925475755883492912321 = (721360777394706472002926642831828298065620161 : Int) * 766321562447920944891800141925475755883492912321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082E2LogP1 * (q11EdgeS005G001082E2LogY ^ 2)) = q11EdgeS005G001082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E2LogY ^ 2) 1 q11EdgeS005G001082E2LogP1 q11EdgeS005G001082E2LogP2 q11EdgeS005G001082E2LogP1_exact hBridge19
theorem q11EdgeS005G001082E2LogP3_exact : (q11EdgeS005G001082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082E2LogP3 := by
  have hBridge1 : q11EdgeS005G001082E2LogP3 = N3.frac (19374423429580410058730146576672507130873338239668662541340021143841) (670836321123909197281620343736903796794781504291150067893899282180782369) := by simp only [q11EdgeS005G001082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E2LogP2 = N3.frac (721360777394706472002926642831828298065620161) (766321562447920944891800141925475755883492912321) := by simp only [q11EdgeS005G001082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge10 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge9.trans hBridge8
  have hInt11 : (766321562447920944891800141925475755883492912321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (670836321123909197281620343736903796794781504291150067893899282180782369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (721360777394706472002926642831828298065620161 : Int) * (26858160350156271862881 : Int) * (670836321123909197281620343736903796794781504291150067893899282180782369 : Int) = (19374423429580410058730146576672507130873338239668662541340021143841 : Int) * 766321562447920944891800141925475755883492912321 * 875397945192882518049889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E2LogP2 * (q11EdgeS005G001082E2LogY ^ 2)) = N3.frac (19374423429580410058730146576672507130873338239668662541340021143841) (670836321123909197281620343736903796794781504291150067893899282180782369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (670836321123909197281620343736903796794781504291150067893899282180782369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (670836321123909197281620343736903796794781504291150067893899282180782369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19374423429580410058730146576672507130873338239668662541340021143841 : Int) * 670836321123909197281620343736903796794781504291150067893899282180782369 = (19374423429580410058730146576672507130873338239668662541340021143841 : Int) * 670836321123909197281620343736903796794781504291150067893899282180782369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082E2LogP2 * (q11EdgeS005G001082E2LogY ^ 2)) = q11EdgeS005G001082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E2LogY ^ 2) 2 q11EdgeS005G001082E2LogP2 q11EdgeS005G001082E2LogP3 q11EdgeS005G001082E2LogP2_exact hBridge19
theorem q11EdgeS005G001082E2LogP4_exact : (q11EdgeS005G001082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082E2LogP4 := by
  have hBridge1 : q11EdgeS005G001082E2LogP4 = N3.frac (520361371163495263817713017735335396580325351568406002440517026901204941682537961529665921) (587248737072622800484633584377067597340031606758709630446729594336859440437412280831442193607041) := by simp only [q11EdgeS005G001082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E2LogP3 = N3.frac (19374423429580410058730146576672507130873338239668662541340021143841) (670836321123909197281620343736903796794781504291150067893899282180782369) := by simp only [q11EdgeS005G001082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge10 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge9.trans hBridge8
  have hInt11 : (670836321123909197281620343736903796794781504291150067893899282180782369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (587248737072622800484633584377067597340031606758709630446729594336859440437412280831442193607041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19374423429580410058730146576672507130873338239668662541340021143841 : Int) * (26858160350156271862881 : Int) * (587248737072622800484633584377067597340031606758709630446729594336859440437412280831442193607041 : Int) = (520361371163495263817713017735335396580325351568406002440517026901204941682537961529665921 : Int) * 670836321123909197281620343736903796794781504291150067893899282180782369 * 875397945192882518049889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E2LogP3 * (q11EdgeS005G001082E2LogY ^ 2)) = N3.frac (520361371163495263817713017735335396580325351568406002440517026901204941682537961529665921) (587248737072622800484633584377067597340031606758709630446729594336859440437412280831442193607041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (587248737072622800484633584377067597340031606758709630446729594336859440437412280831442193607041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (587248737072622800484633584377067597340031606758709630446729594336859440437412280831442193607041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (520361371163495263817713017735335396580325351568406002440517026901204941682537961529665921 : Int) * 587248737072622800484633584377067597340031606758709630446729594336859440437412280831442193607041 = (520361371163495263817713017735335396580325351568406002440517026901204941682537961529665921 : Int) * 587248737072622800484633584377067597340031606758709630446729594336859440437412280831442193607041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082E2LogP3 * (q11EdgeS005G001082E2LogY ^ 2)) = q11EdgeS005G001082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E2LogY ^ 2) 3 q11EdgeS005G001082E2LogP3 q11EdgeS005G001082E2LogP4 q11EdgeS005G001082E2LogP3_exact hBridge19
theorem q11EdgeS005G001082E2LogP5_exact : (q11EdgeS005G001082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082E2LogP5 := by
  have hBridge1 : q11EdgeS005G001082E2LogP5 = N3.frac (13975949146736339702924720279918046511671765001837318767092563706522947760108654252706191761904673555820250578401) (514076337750489330432577930707172904792943279313765445219679087634170325686929493573118070424769594083514390206099668449) := by simp only [q11EdgeS005G001082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E2LogP4 = N3.frac (520361371163495263817713017735335396580325351568406002440517026901204941682537961529665921) (587248737072622800484633584377067597340031606758709630446729594336859440437412280831442193607041) := by simp only [q11EdgeS005G001082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge10 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge9.trans hBridge8
  have hInt11 : (587248737072622800484633584377067597340031606758709630446729594336859440437412280831442193607041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (514076337750489330432577930707172904792943279313765445219679087634170325686929493573118070424769594083514390206099668449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (520361371163495263817713017735335396580325351568406002440517026901204941682537961529665921 : Int) * (26858160350156271862881 : Int) * (514076337750489330432577930707172904792943279313765445219679087634170325686929493573118070424769594083514390206099668449 : Int) = (13975949146736339702924720279918046511671765001837318767092563706522947760108654252706191761904673555820250578401 : Int) * 587248737072622800484633584377067597340031606758709630446729594336859440437412280831442193607041 * 875397945192882518049889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E2LogP4 * (q11EdgeS005G001082E2LogY ^ 2)) = N3.frac (13975949146736339702924720279918046511671765001837318767092563706522947760108654252706191761904673555820250578401) (514076337750489330432577930707172904792943279313765445219679087634170325686929493573118070424769594083514390206099668449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (514076337750489330432577930707172904792943279313765445219679087634170325686929493573118070424769594083514390206099668449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (514076337750489330432577930707172904792943279313765445219679087634170325686929493573118070424769594083514390206099668449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13975949146736339702924720279918046511671765001837318767092563706522947760108654252706191761904673555820250578401 : Int) * 514076337750489330432577930707172904792943279313765445219679087634170325686929493573118070424769594083514390206099668449 = (13975949146736339702924720279918046511671765001837318767092563706522947760108654252706191761904673555820250578401 : Int) * 514076337750489330432577930707172904792943279313765445219679087634170325686929493573118070424769594083514390206099668449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082E2LogP4 * (q11EdgeS005G001082E2LogY ^ 2)) = q11EdgeS005G001082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E2LogY ^ 2) 4 q11EdgeS005G001082E2LogP4 q11EdgeS005G001082E2LogP5 q11EdgeS005G001082E2LogP4_exact hBridge19
theorem q11EdgeS005G001082E2LogP6_exact : (q11EdgeS005G001082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082E2LogP6 := by
  have hBridge1 : q11EdgeS005G001082E2LogP6 = N3.frac (375368283228674338521914111483651066231487043889254102487082755513823448986252080559539945478125083298821024757182513498220942012233281) (450021369739060621100284273793415380327403108135718598349748685271474824757704797296154429879251635798892831856435264376855429727400380941252161) := by simp only [q11EdgeS005G001082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082E2LogP5 = N3.frac (13975949146736339702924720279918046511671765001837318767092563706522947760108654252706191761904673555820250578401) (514076337750489330432577930707172904792943279313765445219679087634170325686929493573118070424769594083514390206099668449) := by simp only [q11EdgeS005G001082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge10 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge9.trans hBridge8
  have hInt11 : (514076337750489330432577930707172904792943279313765445219679087634170325686929493573118070424769594083514390206099668449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (450021369739060621100284273793415380327403108135718598349748685271474824757704797296154429879251635798892831856435264376855429727400380941252161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13975949146736339702924720279918046511671765001837318767092563706522947760108654252706191761904673555820250578401 : Int) * (26858160350156271862881 : Int) * (450021369739060621100284273793415380327403108135718598349748685271474824757704797296154429879251635798892831856435264376855429727400380941252161 : Int) = (375368283228674338521914111483651066231487043889254102487082755513823448986252080559539945478125083298821024757182513498220942012233281 : Int) * 514076337750489330432577930707172904792943279313765445219679087634170325686929493573118070424769594083514390206099668449 * 875397945192882518049889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082E2LogP5 * (q11EdgeS005G001082E2LogY ^ 2)) = N3.frac (375368283228674338521914111483651066231487043889254102487082755513823448986252080559539945478125083298821024757182513498220942012233281) (450021369739060621100284273793415380327403108135718598349748685271474824757704797296154429879251635798892831856435264376855429727400380941252161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (450021369739060621100284273793415380327403108135718598349748685271474824757704797296154429879251635798892831856435264376855429727400380941252161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (450021369739060621100284273793415380327403108135718598349748685271474824757704797296154429879251635798892831856435264376855429727400380941252161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (375368283228674338521914111483651066231487043889254102487082755513823448986252080559539945478125083298821024757182513498220942012233281 : Int) * 450021369739060621100284273793415380327403108135718598349748685271474824757704797296154429879251635798892831856435264376855429727400380941252161 = (375368283228674338521914111483651066231487043889254102487082755513823448986252080559539945478125083298821024757182513498220942012233281 : Int) * 450021369739060621100284273793415380327403108135718598349748685271474824757704797296154429879251635798892831856435264376855429727400380941252161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082E2LogP5 * (q11EdgeS005G001082E2LogY ^ 2)) = q11EdgeS005G001082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E2LogY ^ 2) 5 q11EdgeS005G001082E2LogP5 q11EdgeS005G001082E2LogP6 q11EdgeS005G001082E2LogP5_exact hBridge19
def q11EdgeS005G001082E2LogPositive : QI := ⟨((372928681955 : Rat) / 1099511627776), ((93232170655 : Rat) / 274877906944)⟩
theorem q11EdgeS005G001082E2LogPositive_exact : logPos q11EdgeS005G001082E2LogArgument q11EdgeS005G001082E2LogK = q11EdgeS005G001082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082E2LogArgument q11EdgeS005G001082E2LogK q11EdgeS005G001082E2LogDown q11EdgeS005G001082E2LogUp q11EdgeS005G001082E2LogY q11EdgeS005G001082E2LogH0 q11EdgeS005G001082E2LogP6 q11EdgeS005G001082E2LogPositive
    q11EdgeS005G001082E2LogDown_exact q11EdgeS005G001082E2LogUp_exact q11EdgeS005G001082E2LogY_exact q11EdgeS005G001082E2LogH0_exact q11EdgeS005G001082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082E2LogDown = N3.frac (385871219279) (549755813888) := by simp only [q11EdgeS005G001082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082E2LogUp = N3.frac (771742438559) (1099511627776) := by simp only [q11EdgeS005G001082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082E2LogY = N3.frac (-163884594609) (935627033167) := by simp only [q11EdgeS005G001082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082E2LogH0 = N3.frac (199981615381296918336895353177182015952965718111988035034888650086277769365014894536139180409504744062850808709602466617228) (197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865) := by simp only [q11EdgeS005G001082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082E2LogP6 = N3.frac (375368283228674338521914111483651066231487043889254102487082755513823448986252080559539945478125083298821024757182513498220942012233281) (450021369739060621100284273793415380327403108135718598349748685271474824757704797296154429879251635798892831856435264376855429727400380941252161) := by simp only [q11EdgeS005G001082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (385871219279 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (935627033167 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-163884594609 : Int) * 1 < (0 : Int) * 935627033167 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G001082E2LogY) = N3.frac (163884594609) (935627033167) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-163884594609) (935627033167))
  have hInt18 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-163884594609 : Int) * (199981615381296918336895353177182015952965718111988035034888650086277769365014894536139180409504744062850808709602466617228 : Int) * (185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455 : Int) = (-32773905966016804422303073443098354833457157524057727984751215590844885106154265338302058681413199591202604402221006647110866355323852 : Int) * 935627033167 * 197919390033938392216542503322261568345283162535799696409576448739155575389467855025650457113536293722153040229348372352865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogH0) = N3.frac (-32773905966016804422303073443098354833457157524057727984751215590844885106154265338302058681413199591202604402221006647110866355323852) (185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-32773905966016804422303073443098354833457157524057727984751215590844885106154265338302058681413199591202604402221006647110866355323852 : Int) * (185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455 : Int) = (-65547811932033608844606146886196709666914315048115455969502431181689770212308530676604117362826399182405208804442013294221732710647704 : Int) * 1 * 185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogH0)) = N3.frac (-65547811932033608844606146886196709666914315048115455969502431181689770212308530676604117362826399182405208804442013294221732710647704) (185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (450021369739060621100284273793415380327403108135718598349748685271474824757704797296154429879251635798892831856435264376855429727400380941252161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (421052159030706841873619294269640360955795107174676872555559064620608820262582579118604092686188546052749708133219511285512528736722473987609370318457423887 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (163884594609 : Int) * (375368283228674338521914111483651066231487043889254102487082755513823448986252080559539945478125083298821024757182513498220942012233281 : Int) * (421052159030706841873619294269640360955795107174676872555559064620608820262582579118604092686188546052749708133219511285512528736722473987609370318457423887 : Int) = (61517078926007587613145126423214586520557863539026199277485696046417615432710114236783013852224491953821640049976808885679609524388947975422982129 : Int) * 935627033167 * 450021369739060621100284273793415380327403108135718598349748685271474824757704797296154429879251635798892831856435264376855429727400380941252161 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G001082E2LogY) * q11EdgeS005G001082E2LogP6) = N3.frac (61517078926007587613145126423214586520557863539026199277485696046417615432710114236783013852224491953821640049976808885679609524388947975422982129) (421052159030706841873619294269640360955795107174676872555559064620608820262582579118604092686188546052749708133219511285512528736722473987609370318457423887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (935627033167 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-163884594609 : Int) * (-163884594609 : Int) * (875397945192882518049889 : Int) = (26858160350156271862881 : Int) * 935627033167 * 935627033167 := by decide +kernel
  have hBridge37 : (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) = N3.frac (26858160350156271862881) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G001082E2LogY ^ 2) = (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogY) := pow_two q11EdgeS005G001082E2LogY
  have hBridge39 : (q11EdgeS005G001082E2LogY ^ 2) = N3.frac (26858160350156271862881) (875397945192882518049889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 875397945192882518049889 - (26858160350156271862881 : Int) * 1) * (875397945192882518049889 : Int) = (848539784842726246187008 : Int) * 1 * 875397945192882518049889 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G001082E2LogY ^ 2)) = N3.frac (848539784842726246187008) (875397945192882518049889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (421052159030706841873619294269640360955795107174676872555559064620608820262582579118604092686188546052749708133219511285512528736722473987609370318457423887 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (875397945192882518049889 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (408133821187756454314761002903952716571214615008405979986565758561931927103642505906464924580553155499364484441134447637120164499190546745905011329402404864 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (848539784842726246187008 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (61517078926007587613145126423214586520557863539026199277485696046417615432710114236783013852224491953821640049976808885679609524388947975422982129 : Int) * 875397945192882518049889 * (408133821187756454314761002903952716571214615008405979986565758561931927103642505906464924580553155499364484441134447637120164499190546745905011329402404864 : Int) = (61517078926007587613145126423214586520557863539026199277485696046417615432710114236783013852224491953821640049976808885679609524388947975422982129 : Int) * 421052159030706841873619294269640360955795107174676872555559064620608820262582579118604092686188546052749708133219511285512528736722473987609370318457423887 * (848539784842726246187008 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G001082E2LogY) * q11EdgeS005G001082E2LogP6) / ((1 : Rat) - (q11EdgeS005G001082E2LogY ^ 2))) = N3.frac (61517078926007587613145126423214586520557863539026199277485696046417615432710114236783013852224491953821640049976808885679609524388947975422982129) (408133821187756454314761002903952716571214615008405979986565758561931927103642505906464924580553155499364484441134447637120164499190546745905011329402404864) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (408133821187756454314761002903952716571214615008405979986565758561931927103642505906464924580553155499364484441134447637120164499190546745905011329402404864 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (204066910593878227157380501451976358285607307504202989993282879280965963551821252953232462290276577749682242220567223818560082249595273372952505664701202432 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (61517078926007587613145126423214586520557863539026199277485696046417615432710114236783013852224491953821640049976808885679609524388947975422982129 : Int) * (204066910593878227157380501451976358285607307504202989993282879280965963551821252953232462290276577749682242220567223818560082249595273372952505664701202432 : Int) = (61517078926007587613145126423214586520557863539026199277485696046417615432710114236783013852224491953821640049976808885679609524388947975422982129 : Int) * 1 * 408133821187756454314761002903952716571214615008405979986565758561931927103642505906464924580553155499364484441134447637120164499190546745905011329402404864 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G001082E2LogY) * q11EdgeS005G001082E2LogP6) / ((1 : Rat) - (q11EdgeS005G001082E2LogY ^ 2)))) = N3.frac (61517078926007587613145126423214586520557863539026199277485696046417615432710114236783013852224491953821640049976808885679609524388947975422982129) (204066910593878227157380501451976358285607307504202989993282879280965963551821252953232462290276577749682242220567223818560082249595273372952505664701202432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G001082E2LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082E2LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G001082E2LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G001082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((771742438559 : Int) * 549755813888 - (385871219279 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G001082E2LogUp - q11EdgeS005G001082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (771742438558 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (385871219279 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (771742438558 : Int) = (1 : Int) * 1099511627776 * (385871219279 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082E2LogUp - q11EdgeS005G001082E2LogDown) / q11EdgeS005G001082E2LogDown) = N3.frac (1) (771742438558) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (204066910593878227157380501451976358285607307504202989993282879280965963551821252953232462290276577749682242220567223818560082249595273372952505664701202432 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-65547811932033608844606146886196709666914315048115455969502431181689770212308530676604117362826399182405208804442013294221732710647704 : Int) * 204066910593878227157380501451976358285607307504202989993282879280965963551821252953232462290276577749682242220567223818560082249595273372952505664701202432 - (61517078926007587613145126423214586520557863539026199277485696046417615432710114236783013852224491953821640049976808885679609524388947975422982129 : Int) * 185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455) * (11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760 : Int) = (-3972851877220530957001649103374318041777904652164991353287374057023209845304782377351189368687150329716946099736574083185927117185335921930056253733406147783 : Int) * 185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455 * 204066910593878227157380501451976358285607307504202989993282879280965963551821252953232462290276577749682242220567223818560082249595273372952505664701202432 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082E2LogY) * q11EdgeS005G001082E2LogP6) / ((1 : Rat) - (q11EdgeS005G001082E2LogY ^ 2))))) = N3.frac (-3972851877220530957001649103374318041777904652164991353287374057023209845304782377351189368687150329716946099736574083185927117185335921930056253733406147783) (11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G001082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1070373543039636849752037771211500139780845824502102322543197475476563262496010676615503828617592980979206402028197985651092960713171008635748654514176000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-3972851877220530957001649103374318041777904652164991353287374057023209845304782377351189368687150329716946099736574083185927117185335921930056253733406147783 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760) * (1070373543039636849752037771211500139780845824502102322543197475476563262496010676615503828617592980979206402028197985651092960713171008635748654514176000000000000000000000 : Int) = (363045723684725863709187320817012835115511667232837613419642069019068990643848732805600387754280631837043010635695396464157230510336650391050140892592233081427345236311017 : Int) * 11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082E2LogY) * q11EdgeS005G001082E2LogP6) / ((1 : Rat) - (q11EdgeS005G001082E2LogY ^ 2))))) + ((q11EdgeS005G001082E2LogK : Rat) * L2.lo)) = N3.frac (363045723684725863709187320817012835115511667232837613419642069019068990643848732805600387754280631837043010635695396464157230510336650391050140892592233081427345236311017) (1070373543039636849752037771211500139780845824502102322543197475476563262496010676615503828617592980979206402028197985651092960713171008635748654514176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (204066910593878227157380501451976358285607307504202989993282879280965963551821252953232462290276577749682242220567223818560082249595273372952505664701202432 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-65547811932033608844606146886196709666914315048115455969502431181689770212308530676604117362826399182405208804442013294221732710647704 : Int) * 204066910593878227157380501451976358285607307504202989993282879280965963551821252953232462290276577749682242220567223818560082249595273372952505664701202432 + (61517078926007587613145126423214586520557863539026199277485696046417615432710114236783013852224491953821640049976808885679609524388947975422982129 : Int) * 185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455) * (11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760 : Int) = (-3972851870453652275140814465928354135224300134903626363994492136499783280198844679753076802641018805972251984816193677688478139760578874247271976436878113593 : Int) * 185178731703676085350021667401962832095641686821889314377471314820891988866494609736564607873515332971035136453314414866191487182473455 * 204066910593878227157380501451976358285607307504202989993282879280965963551821252953232462290276577749682242220567223818560082249595273372952505664701202432 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082E2LogY) * q11EdgeS005G001082E2LogP6) / ((1 : Rat) - (q11EdgeS005G001082E2LogY ^ 2))))) = N3.frac (-3972851870453652275140814465928354135224300134903626363994492136499783280198844679753076802641018805972251984816193677688478139760578874247271976436878113593) (11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (771742438558 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-3972851870453652275140814465928354135224300134903626363994492136499783280198844679753076802641018805972251984816193677688478139760578874247271976436878113593 : Int) * 771742438558 + (1 : Int) * 11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760) * (11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760 : Int) = (-3972851870439108977374742746622193718778442861302559937680722284482720845523025686569442691391120233790166271268031000178372853494875218868578002976523778873 : Int) * 11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760 * 771742438558 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082E2LogY) * q11EdgeS005G001082E2LogP6) / ((1 : Rat) - (q11EdgeS005G001082E2LogY ^ 2))))) + ((q11EdgeS005G001082E2LogUp - q11EdgeS005G001082E2LogDown) / q11EdgeS005G001082E2LogDown)) = N3.frac (-3972851870439108977374742746622193718778442861302559937680722284482720845523025686569442691391120233790166271268031000178372853494875218868578002976523778873) (11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G001082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1070373543039636849752037771211500139780845824502102322543197475476563262496010676615503828617592980979206402028197985651092960713171008635748654514176000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-3972851870439108977374742746622193718778442861302559937680722284482720845523025686569442691391120233790166271268031000178372853494875218868578002976523778873 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760) * (1070373543039636849752037771211500139780845824502102322543197475476563262496010676615503828617592980979206402028197985651092960713171008635748654514176000000000000000000000 : Int) = (363045724331452660778558547779558957236666234802788681850767726525365164143088392033181393355341524403648351011071935197047053185335115010829637589122585573331831683793943 : Int) * 11223680082663302493655927579858699705708401912731164449630558360453127995350168912427785425965211776232523322131197310020804523727740035512387811558566133760 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082E2LogY) * q11EdgeS005G001082E2LogP6) / ((1 : Rat) - (q11EdgeS005G001082E2LogY ^ 2))))) + ((q11EdgeS005G001082E2LogUp - q11EdgeS005G001082E2LogDown) / q11EdgeS005G001082E2LogDown)) + ((q11EdgeS005G001082E2LogK : Rat) * L2.hi)) = N3.frac (363045724331452660778558547779558957236666234802788681850767726525365164143088392033181393355341524403648351011071935197047053185335115010829637589122585573331831683793943) (1070373543039636849752037771211500139780845824502102322543197475476563262496010676615503828617592980979206402028197985651092960713171008635748654514176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1070373543039636849752037771211500139780845824502102322543197475476563262496010676615503828617592980979206402028197985651092960713171008635748654514176000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (372928681955 : Int) * 1070373543039636849752037771211500139780845824502102322543197475476563262496010676615503828617592980979206402028197985651092960713171008635748654514176000000000000000000000 ≤ (363045723684725863709187320817012835115511667232837613419642069019068990643848732805600387754280631837043010635695396464157230510336650391050140892592233081427345236311017 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (363045723684725863709187320817012835115511667232837613419642069019068990643848732805600387754280631837043010635695396464157230510336650391050140892592233081427345236311017 : Int) * 1099511627776 < ((372928681955 : Int)+1) * 1070373543039636849752037771211500139780845824502102322543197475476563262496010676615503828617592980979206402028197985651092960713171008635748654514176000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082E2LogY) * q11EdgeS005G001082E2LogP6) / ((1 : Rat) - (q11EdgeS005G001082E2LogY ^ 2))))) + ((q11EdgeS005G001082E2LogK : Rat) * L2.lo))) = N3.frac (372928681955) 1099511627776 := root129_rdn_cert (372928681955 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1070373543039636849752037771211500139780845824502102322543197475476563262496010676615503828617592980979206402028197985651092960713171008635748654514176000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((372928682620 : Int)-1) * 1070373543039636849752037771211500139780845824502102322543197475476563262496010676615503828617592980979206402028197985651092960713171008635748654514176000000000000000000000 < (363045724331452660778558547779558957236666234802788681850767726525365164143088392033181393355341524403648351011071935197047053185335115010829637589122585573331831683793943 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (363045724331452660778558547779558957236666234802788681850767726525365164143088392033181393355341524403648351011071935197047053185335115010829637589122585573331831683793943 : Int) * 1099511627776 ≤ (372928682620 : Int) * 1070373543039636849752037771211500139780845824502102322543197475476563262496010676615503828617592980979206402028197985651092960713171008635748654514176000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082E2LogY) * q11EdgeS005G001082E2LogP6) / ((1 : Rat) - (q11EdgeS005G001082E2LogY ^ 2))))) + ((q11EdgeS005G001082E2LogUp - q11EdgeS005G001082E2LogDown) / q11EdgeS005G001082E2LogDown)) + ((q11EdgeS005G001082E2LogK : Rat) * L2.hi))) = N3.frac (372928682620) 1099511627776 := root129_rup_cert (372928682620 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G001082E2LogPositive.lo = N3.frac (372928681955) (1099511627776) := by simp only [q11EdgeS005G001082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G001082E2LogPositive.hi = N3.frac (93232170655) (274877906944) := by simp only [q11EdgeS005G001082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (372928681955 : Int) * 1099511627776 = (372928681955 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082E2LogY) * q11EdgeS005G001082E2LogP6) / ((1 : Rat) - (q11EdgeS005G001082E2LogY ^ 2))))) + ((q11EdgeS005G001082E2LogK : Rat) * L2.lo))) = q11EdgeS005G001082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (372928682620 : Int) * 274877906944 = (93232170655 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G001082E2LogY * q11EdgeS005G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082E2LogY) * q11EdgeS005G001082E2LogP6) / ((1 : Rat) - (q11EdgeS005G001082E2LogY ^ 2))))) + ((q11EdgeS005G001082E2LogUp - q11EdgeS005G001082E2LogDown) / q11EdgeS005G001082E2LogDown)) + ((q11EdgeS005G001082E2LogK : Rat) * L2.hi))) = q11EdgeS005G001082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G001082E2LogValue : QI := ⟨((372928681955 : Rat) / 1099511627776), ((93232170655 : Rat) / 274877906944)⟩
theorem q11EdgeS005G001082E2LogValue_exact : logI q11EdgeS005G001082E2LogArgument = q11EdgeS005G001082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082E2LogArgument q11EdgeS005G001082E2LogK q11EdgeS005G001082E2LogPositive q11EdgeS005G001082E2LogValue q11EdgeS005G001082E2LogK_exact q11EdgeS005G001082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082E2LogArgument = N3.frac (81343382039368843746514099761255655294748081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57945494459214397845373122565911102025000000 < (81343382039368843746514099761255655294748081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082E2LogPositive.lo = N3.frac (372928681955) (1099511627776) := by simp only [q11EdgeS005G001082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082E2LogPositive.hi = N3.frac (93232170655) (274877906944) := by simp only [q11EdgeS005G001082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082E2LogValue.lo = N3.frac (372928681955) (1099511627776) := by simp only [q11EdgeS005G001082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082E2LogValue.hi = N3.frac (93232170655) (274877906944) := by simp only [q11EdgeS005G001082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (372928681955 : Int) * 1099511627776 = (372928681955 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082E2LogPositive.lo = q11EdgeS005G001082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (93232170655 : Int) * 274877906944 = (93232170655 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082E2LogPositive.hi = q11EdgeS005G001082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082E2AtanMagnitude : Rat := ((3584739110236735954759 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082E2AtanReduced : Rat := ((3584739110236735954759 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082E2AtanRatio : Rat := ((-1106573226376528090482 : Rat) / 20136842003936735954759)
def q11EdgeS005G001082E2AtanDown : Rat := ((-60421099255 : Rat) / 1099511627776)
def q11EdgeS005G001082E2AtanUp : Rat := ((-30210549627 : Rat) / 549755813888)
def q11EdgeS005G001082E2AtanIndex : Nat := 2
theorem q11EdgeS005G001082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082E2AtanArgument = q11EdgeS005G001082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082E2AtanArgument = N3.frac (-3584739110236735954759) (8276051446850000000000) := by simp only [q11EdgeS005G001082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3584739110236735954759 : Int) * 1 < (0 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G001082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G001082E2AtanArgument) = N3.frac (3584739110236735954759) (8276051446850000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3584739110236735954759) (8276051446850000000000))
  have hBridge8 : q11EdgeS005G001082E2AtanMagnitude = N3.frac (3584739110236735954759) (8276051446850000000000) := by simp only [q11EdgeS005G001082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3584739110236735954759 : Int) * 8276051446850000000000 = (3584739110236735954759 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G001082E2AtanArgument) = q11EdgeS005G001082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G001082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082E2AtanMagnitude = q11EdgeS005G001082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G001082E2AtanMagnitude = N3.frac (3584739110236735954759) (8276051446850000000000) := by simp only [q11EdgeS005G001082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3584739110236735954759 : Int) * 1 ≤ (1 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G001082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082E2AtanReduced = N3.frac (3584739110236735954759) (8276051446850000000000) := by simp only [q11EdgeS005G001082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3584739110236735954759 : Int) * 8276051446850000000000 = (3584739110236735954759 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082E2AtanMagnitude = q11EdgeS005G001082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082E2AtanIndex_exact : atIdx q11EdgeS005G001082E2AtanReduced = q11EdgeS005G001082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G001082E2AtanReduced = N3.frac (3584739110236735954759) (8276051446850000000000) := by simp only [q11EdgeS005G001082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 8276051446850000000000 ≤ (3584739110236735954759 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 8276051446850000000000 ≤ (3584739110236735954759 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (3584739110236735954759 : Int) * 8 < (5 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G001082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G001082E2AtanIndex]
theorem q11EdgeS005G001082E2AtanRatio_exact : (q11EdgeS005G001082E2AtanReduced - (q11EdgeS005G001082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082E2AtanReduced * ((q11EdgeS005G001082E2AtanIndex : Rat) / 4)) = q11EdgeS005G001082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G001082E2AtanReduced = N3.frac (3584739110236735954759) (8276051446850000000000) := by simp only [q11EdgeS005G001082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G001082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G001082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G001082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3584739110236735954759 : Int) * 2 - (1 : Int) * 8276051446850000000000) * (8276051446850000000000 : Int) = (-553286613188264045241 : Int) * 8276051446850000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082E2AtanReduced - ((q11EdgeS005G001082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-553286613188264045241) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16552102893700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3584739110236735954759 : Int) * (1 : Int) * (16552102893700000000000 : Int) = (3584739110236735954759 : Int) * 8276051446850000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082E2AtanReduced * ((q11EdgeS005G001082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (3584739110236735954759) (16552102893700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16552102893700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16552102893700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 16552102893700000000000 + (3584739110236735954759 : Int) * 1) * (16552102893700000000000 : Int) = (20136842003936735954759 : Int) * 1 * 16552102893700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082E2AtanReduced * ((q11EdgeS005G001082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20136842003936735954759) (16552102893700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (16552102893700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20136842003936735954759 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20136842003936735954759 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-553286613188264045241 : Int) * 16552102893700000000000 * (20136842003936735954759 : Int) = (-1106573226376528090482 : Int) * 8276051446850000000000 * (20136842003936735954759 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082E2AtanReduced - ((q11EdgeS005G001082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082E2AtanReduced * ((q11EdgeS005G001082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1106573226376528090482) (20136842003936735954759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082E2AtanRatio = N3.frac (-1106573226376528090482) (20136842003936735954759) := by simp only [q11EdgeS005G001082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (20136842003936735954759 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (20136842003936735954759 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1106573226376528090482 : Int) * 20136842003936735954759 = (-1106573226376528090482 : Int) * 20136842003936735954759 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082E2AtanReduced - ((q11EdgeS005G001082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082E2AtanReduced * ((q11EdgeS005G001082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082E2AtanDown_exact : rdn q11EdgeS005G001082E2AtanRatio = q11EdgeS005G001082E2AtanDown := by
  have hBridge1 : q11EdgeS005G001082E2AtanRatio = N3.frac (-1106573226376528090482) (20136842003936735954759) := by simp only [q11EdgeS005G001082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20136842003936735954759 : Nat) := by decide +kernel
  have hInt3 : (-60421099255 : Int) * 20136842003936735954759 ≤ (-1106573226376528090482 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1106573226376528090482 : Int) * 1099511627776 < ((-60421099255 : Int)+1) * 20136842003936735954759 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082E2AtanRatio) = N3.frac (-60421099255) 1099511627776 := root129_rdn_cert (-60421099255 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-60421099255 : Int) * 1099511627776 = (-60421099255 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082E2AtanRatio) = q11EdgeS005G001082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082E2AtanUp_exact : rup q11EdgeS005G001082E2AtanRatio = q11EdgeS005G001082E2AtanUp := by
  have hBridge1 : q11EdgeS005G001082E2AtanRatio = N3.frac (-1106573226376528090482) (20136842003936735954759) := by simp only [q11EdgeS005G001082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20136842003936735954759 : Nat) := by decide +kernel
  have hInt3 : ((-60421099254 : Int)-1) * 20136842003936735954759 < (-1106573226376528090482 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1106573226376528090482 : Int) * 1099511627776 ≤ (-60421099254 : Int) * 20136842003936735954759 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082E2AtanRatio) = N3.frac (-60421099254) 1099511627776 := root129_rup_cert (-60421099254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082E2AtanUp = N3.frac (-30210549627) (549755813888) := by simp only [q11EdgeS005G001082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-60421099254 : Int) * 549755813888 = (-30210549627 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082E2AtanRatio) = q11EdgeS005G001082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082E2AtanH0 : Rat := ((162518283165825083517398403412543443494646420944298790338789258612821913080839894235646481020097544942986780447473319158163 : Rat) / (63 * 2 ^ 400))
def q11EdgeS005G001082E2AtanH1 : Rat := ((44774629563721884557503802154997742506129133013521821719630114862867355384964422397169580144338781 : Rat) / (63 * 2 ^ 320))
def q11EdgeS005G001082E2AtanH2 : Rat := ((111071829325201906439198551059798344784395334692457898700054665643693307263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G001082E2AtanH3 : Rat := ((13122697010644170060137144485015432264433034754109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G001082E2AtanH4 : Rat := ((1205938875694934351615701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G001082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082E2AtanP1 : Rat := ((3650709235182561555025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G001082E2AtanP2 : Rat := ((13327677919847243534804785033123146102750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G001082E2AtanP3 : Rat := ((48655476865525043367725542732786289635023773274360297529790640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G001082E2AtanP4 : Rat := ((177626998735183748463384304530262582830675621624023306661164631225413917490190937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G001082E2AtanP5 : Rat := ((648464524700296491040712993201265841024122822445328591238190945830892611133010314946902410227350693369140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G001082E2AtanP6 : Rat := ((2367355429011642699088259334747296964140352390411204671645014931301761132995307865899140153866819130184400550068654143847900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G001082E2AtanH6_exact : hsum (-q11EdgeS005G001082E2AtanDown ^ 2) 6 0 = q11EdgeS005G001082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge8 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (-3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082E2AtanH5_exact : hsum (-q11EdgeS005G001082E2AtanDown ^ 2) 5 1 = q11EdgeS005G001082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge8 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (-3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3650709235182561555025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH6)) = q11EdgeS005G001082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082E2AtanDown ^ 2) 5 0 q11EdgeS005G001082E2AtanH6 q11EdgeS005G001082E2AtanH5 q11EdgeS005G001082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ca078c4a937269e9 : q11EdgeS005G001082E2AtanH4 = N3.frac (1205938875694934351615701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanH4_exact : hsum (-q11EdgeS005G001082E2AtanDown ^ 2) 4 2 = q11EdgeS005G001082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge8 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (-3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E2AtanH4 = N3.frac (1205938875694934351615701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ca078c4a937269e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3650709235182561555025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-331882657743869232275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH5) = N3.frac (-331882657743869232275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-331882657743869232275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1205938875694934351615701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH5)) = N3.frac (1205938875694934351615701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1205938875694934351615701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1205938875694934351615701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH5)) = q11EdgeS005G001082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082E2AtanDown ^ 2) 4 1 q11EdgeS005G001082E2AtanH5 q11EdgeS005G001082E2AtanH4 q11EdgeS005G001082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_098ccea6bf643087 : q11EdgeS005G001082E2AtanH3 = N3.frac (13122697010644170060137144485015432264433034754109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanH3_exact : hsum (-q11EdgeS005G001082E2AtanDown ^ 2) 3 3 = q11EdgeS005G001082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge8 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (-3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E2AtanH3 = N3.frac (13122697010644170060137144485015432264433034754109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_098ccea6bf643087
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082E2AtanH4 = N3.frac (1205938875694934351615701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ca078c4a937269e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3650709235182561555025 : Int) * (1205938875694934351615701 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-4402532190565171956574144204444987495765447525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH4) = N3.frac (-4402532190565171956574144204444987495765447525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-4402532190565171956574144204444987495765447525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13122697010644170060137144485015432264433034754109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH4)) = N3.frac (13122697010644170060137144485015432264433034754109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13122697010644170060137144485015432264433034754109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13122697010644170060137144485015432264433034754109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH4)) = q11EdgeS005G001082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082E2AtanDown ^ 2) 3 2 q11EdgeS005G001082E2AtanH4 q11EdgeS005G001082E2AtanH3 q11EdgeS005G001082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_01bcd95fdd2973ec : q11EdgeS005G001082E2AtanH2 = N3.frac (111071829325201906439198551059798344784395334692457898700054665643693307263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanH2_exact : hsum (-q11EdgeS005G001082E2AtanDown ^ 2) 2 4 = q11EdgeS005G001082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge8 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (-3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E2AtanH2 = N3.frac (111071829325201906439198551059798344784395334692457898700054665643693307263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01bcd95fdd2973ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082E2AtanH3 = N3.frac (13122697010644170060137144485015432264433034754109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_098ccea6bf643087
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3650709235182561555025 : Int) * (13122697010644170060137144485015432264433034754109 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-47907151167261264909838297401104342547230162141219132321305007548347725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH3) = N3.frac (-47907151167261264909838297401104342547230162141219132321305007548347725) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-47907151167261264909838297401104342547230162141219132321305007548347725 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111071829325201906439198551059798344784395334692457898700054665643693307263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH3)) = N3.frac (111071829325201906439198551059798344784395334692457898700054665643693307263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111071829325201906439198551059798344784395334692457898700054665643693307263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111071829325201906439198551059798344784395334692457898700054665643693307263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH3)) = q11EdgeS005G001082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082E2AtanDown ^ 2) 2 3 q11EdgeS005G001082E2AtanH3 q11EdgeS005G001082E2AtanH2 q11EdgeS005G001082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f25510b30f84921d : q11EdgeS005G001082E2AtanH1 = N3.frac (44774629563721884557503802154997742506129133013521821719630114862867355384964422397169580144338781) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanH1_exact : hsum (-q11EdgeS005G001082E2AtanDown ^ 2) 1 5 = q11EdgeS005G001082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge8 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (-3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E2AtanH1 = N3.frac (44774629563721884557503802154997742506129133013521821719630114862867355384964422397169580144338781) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f25510b30f84921d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082E2AtanH2 = N3.frac (111071829325201906439198551059798344784395334692457898700054665643693307263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01bcd95fdd2973ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3650709235182561555025 : Int) * (111071829325201906439198551059798344784395334692457898700054665643693307263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-81098190617227172791653674562851900527661955967886449257758901399258856429029153312623681329315 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH2) = N3.frac (-81098190617227172791653674562851900527661955967886449257758901399258856429029153312623681329315) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-81098190617227172791653674562851900527661955967886449257758901399258856429029153312623681329315 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44774629563721884557503802154997742506129133013521821719630114862867355384964422397169580144338781 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH2)) = N3.frac (44774629563721884557503802154997742506129133013521821719630114862867355384964422397169580144338781) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44774629563721884557503802154997742506129133013521821719630114862867355384964422397169580144338781 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44774629563721884557503802154997742506129133013521821719630114862867355384964422397169580144338781 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH2)) = q11EdgeS005G001082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082E2AtanDown ^ 2) 1 4 q11EdgeS005G001082E2AtanH2 q11EdgeS005G001082E2AtanH1 q11EdgeS005G001082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9d24a7453ed0350a : q11EdgeS005G001082E2AtanH0 = N3.frac (162518283165825083517398403412543443494646420944298790338789258612821913080839894235646481020097544942986780447473319158163) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanH0_exact : hsum (-q11EdgeS005G001082E2AtanDown ^ 2) 0 6 = q11EdgeS005G001082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge8 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (-3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082E2AtanH0 = N3.frac (162518283165825083517398403412543443494646420944298790338789258612821913080839894235646481020097544942986780447473319158163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d24a7453ed0350a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082E2AtanH1 = N3.frac (44774629563721884557503802154997742506129133013521821719630114862867355384964422397169580144338781) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f25510b30f84921d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3650709235182561555025 : Int) * (44774629563721884557503802154997742506129133013521821719630114862867355384964422397169580144338781 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-163459153650157630924504423646304588125044003942290969542280849238887106221101026021176236551138437475119386809772924525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH1) = N3.frac (-163459153650157630924504423646304588125044003942290969542280849238887106221101026021176236551138437475119386809772924525) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-163459153650157630924504423646304588125044003942290969542280849238887106221101026021176236551138437475119386809772924525 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162518283165825083517398403412543443494646420944298790338789258612821913080839894235646481020097544942986780447473319158163 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH1)) = N3.frac (162518283165825083517398403412543443494646420944298790338789258612821913080839894235646481020097544942986780447473319158163) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162518283165825083517398403412543443494646420944298790338789258612821913080839894235646481020097544942986780447473319158163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162518283165825083517398403412543443494646420944298790338789258612821913080839894235646481020097544942986780447473319158163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082E2AtanDown ^ 2)) * q11EdgeS005G001082E2AtanH1)) = q11EdgeS005G001082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082E2AtanDown ^ 2) 0 5 q11EdgeS005G001082E2AtanH1 q11EdgeS005G001082E2AtanH0 q11EdgeS005G001082E2AtanH1_exact hBridge33
theorem q11EdgeS005G001082E2AtanP0_exact : (q11EdgeS005G001082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G001082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0ea685940671dc1b : q11EdgeS005G001082E2AtanP1 = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanP1_exact : (q11EdgeS005G001082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G001082E2AtanP1 = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ea685940671dc1b
  have hBridge2 : q11EdgeS005G001082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge10 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3650709235182561555025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082E2AtanP0 * (q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3650709235182561555025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3650709235182561555025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082E2AtanP0 * (q11EdgeS005G001082E2AtanDown ^ 2)) = q11EdgeS005G001082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E2AtanDown ^ 2) 0 q11EdgeS005G001082E2AtanP0 q11EdgeS005G001082E2AtanP1 q11EdgeS005G001082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_28ee8066fb84543e : q11EdgeS005G001082E2AtanP2 = N3.frac (13327677919847243534804785033123146102750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanP2_exact : (q11EdgeS005G001082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G001082E2AtanP2 = N3.frac (13327677919847243534804785033123146102750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28ee8066fb84543e
  have hBridge2 : q11EdgeS005G001082E2AtanP1 = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ea685940671dc1b
  have hBridge3 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge10 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3650709235182561555025 : Int) * (3650709235182561555025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13327677919847243534804785033123146102750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082E2AtanP1 * (q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (13327677919847243534804785033123146102750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13327677919847243534804785033123146102750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13327677919847243534804785033123146102750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082E2AtanP1 * (q11EdgeS005G001082E2AtanDown ^ 2)) = q11EdgeS005G001082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E2AtanDown ^ 2) 1 q11EdgeS005G001082E2AtanP1 q11EdgeS005G001082E2AtanP2 q11EdgeS005G001082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4611f98ae0dda98f : q11EdgeS005G001082E2AtanP3 = N3.frac (48655476865525043367725542732786289635023773274360297529790640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanP3_exact : (q11EdgeS005G001082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G001082E2AtanP3 = N3.frac (48655476865525043367725542732786289635023773274360297529790640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4611f98ae0dda98f
  have hBridge2 : q11EdgeS005G001082E2AtanP2 = N3.frac (13327677919847243534804785033123146102750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28ee8066fb84543e
  have hBridge3 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge10 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13327677919847243534804785033123146102750625 : Int) * (3650709235182561555025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (48655476865525043367725542732786289635023773274360297529790640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082E2AtanP2 * (q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (48655476865525043367725542732786289635023773274360297529790640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48655476865525043367725542732786289635023773274360297529790640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (48655476865525043367725542732786289635023773274360297529790640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082E2AtanP2 * (q11EdgeS005G001082E2AtanDown ^ 2)) = q11EdgeS005G001082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E2AtanDown ^ 2) 2 q11EdgeS005G001082E2AtanP2 q11EdgeS005G001082E2AtanP3 q11EdgeS005G001082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7d7c6f2b71263da9 : q11EdgeS005G001082E2AtanP4 = N3.frac (177626998735183748463384304530262582830675621624023306661164631225413917490190937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanP4_exact : (q11EdgeS005G001082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G001082E2AtanP4 = N3.frac (177626998735183748463384304530262582830675621624023306661164631225413917490190937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d7c6f2b71263da9
  have hBridge2 : q11EdgeS005G001082E2AtanP3 = N3.frac (48655476865525043367725542732786289635023773274360297529790640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4611f98ae0dda98f
  have hBridge3 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge10 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48655476865525043367725542732786289635023773274360297529790640625 : Int) * (3650709235182561555025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (177626998735183748463384304530262582830675621624023306661164631225413917490190937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082E2AtanP3 * (q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (177626998735183748463384304530262582830675621624023306661164631225413917490190937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177626998735183748463384304530262582830675621624023306661164631225413917490190937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (177626998735183748463384304530262582830675621624023306661164631225413917490190937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082E2AtanP3 * (q11EdgeS005G001082E2AtanDown ^ 2)) = q11EdgeS005G001082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E2AtanDown ^ 2) 3 q11EdgeS005G001082E2AtanP3 q11EdgeS005G001082E2AtanP4 q11EdgeS005G001082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2034178fe30c2d72 : q11EdgeS005G001082E2AtanP5 = N3.frac (648464524700296491040712993201265841024122822445328591238190945830892611133010314946902410227350693369140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanP5_exact : (q11EdgeS005G001082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G001082E2AtanP5 = N3.frac (648464524700296491040712993201265841024122822445328591238190945830892611133010314946902410227350693369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2034178fe30c2d72
  have hBridge2 : q11EdgeS005G001082E2AtanP4 = N3.frac (177626998735183748463384304530262582830675621624023306661164631225413917490190937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d7c6f2b71263da9
  have hBridge3 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge10 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177626998735183748463384304530262582830675621624023306661164631225413917490190937890625 : Int) * (3650709235182561555025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (648464524700296491040712993201265841024122822445328591238190945830892611133010314946902410227350693369140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082E2AtanP4 * (q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (648464524700296491040712993201265841024122822445328591238190945830892611133010314946902410227350693369140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (648464524700296491040712993201265841024122822445328591238190945830892611133010314946902410227350693369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (648464524700296491040712993201265841024122822445328591238190945830892611133010314946902410227350693369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082E2AtanP4 * (q11EdgeS005G001082E2AtanDown ^ 2)) = q11EdgeS005G001082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E2AtanDown ^ 2) 4 q11EdgeS005G001082E2AtanP4 q11EdgeS005G001082E2AtanP5 q11EdgeS005G001082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_88ce321db74ed8fb : q11EdgeS005G001082E2AtanP6 = N3.frac (2367355429011642699088259334747296964140352390411204671645014931301761132995307865899140153866819130184400550068654143847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanP6_exact : (q11EdgeS005G001082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G001082E2AtanP6 = N3.frac (2367355429011642699088259334747296964140352390411204671645014931301761132995307865899140153866819130184400550068654143847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88ce321db74ed8fb
  have hBridge2 : q11EdgeS005G001082E2AtanP5 = N3.frac (648464524700296491040712993201265841024122822445328591238190945830892611133010314946902410227350693369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2034178fe30c2d72
  have hBridge3 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60421099255 : Int) * (-60421099255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3650709235182561555025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082E2AtanDown ^ 2) = (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanDown) := pow_two q11EdgeS005G001082E2AtanDown
  have hBridge10 : (q11EdgeS005G001082E2AtanDown ^ 2) = N3.frac (3650709235182561555025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (648464524700296491040712993201265841024122822445328591238190945830892611133010314946902410227350693369140625 : Int) * (3650709235182561555025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2367355429011642699088259334747296964140352390411204671645014931301761132995307865899140153866819130184400550068654143847900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082E2AtanP5 * (q11EdgeS005G001082E2AtanDown ^ 2)) = N3.frac (2367355429011642699088259334747296964140352390411204671645014931301761132995307865899140153866819130184400550068654143847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2367355429011642699088259334747296964140352390411204671645014931301761132995307865899140153866819130184400550068654143847900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2367355429011642699088259334747296964140352390411204671645014931301761132995307865899140153866819130184400550068654143847900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082E2AtanP5 * (q11EdgeS005G001082E2AtanDown ^ 2)) = q11EdgeS005G001082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082E2AtanDown ^ 2) 5 q11EdgeS005G001082E2AtanP5 q11EdgeS005G001082E2AtanP6 q11EdgeS005G001082E2AtanP5_exact hBridge19
def q11EdgeS005G001082E2AtanSeries : QI := ⟨((-154324135739708510511662222079058269414016418885261109348654282792334931979918319332553423019612109014011572495270198948901948155267006541415810532367378162345 : Rat) / (819 * 2 ^ 520)), ((-154324135737151780426138038571434912184631091667568780595976322424080908502510597320729847577378824454056263522065910475755072995897249347003795638095569476951 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS005G001082E2AtanShifted : QI := ⟨((547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883 : Rat) / (390529632568359375 * 2 ^ 520)), ((109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS005G001082E2AtanPositive : QI := ⟨((547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883 : Rat) / (390529632568359375 * 2 ^ 520)), ((109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS005G001082E2AtanValue : QI := ⟨((-449425547869 : Rat) / 1099511627776), ((-449425547867 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4fe04790695f4da2 : q11EdgeS005G001082E2AtanSeries.lo = N3.frac (-154324135739708510511662222079058269414016418885261109348654282792334931979918319332553423019612109014011572495270198948901948155267006541415810532367378162345) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5779a19af76479b : q11EdgeS005G001082E2AtanSeries.hi = N3.frac (-154324135737151780426138038571434912184631091667568780595976322424080908502510597320729847577378824454056263522065910475755072995897249347003795638095569476951) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanSeries_exact : atser q11EdgeS005G001082E2AtanRatio = q11EdgeS005G001082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082E2AtanRatio q11EdgeS005G001082E2AtanDown q11EdgeS005G001082E2AtanUp q11EdgeS005G001082E2AtanH0 q11EdgeS005G001082E2AtanP6 q11EdgeS005G001082E2AtanSeries
    q11EdgeS005G001082E2AtanDown_exact q11EdgeS005G001082E2AtanUp_exact q11EdgeS005G001082E2AtanH0_exact q11EdgeS005G001082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082E2AtanDown = N3.frac (-60421099255) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082E2AtanUp = N3.frac (-30210549627) (549755813888) := by simp only [q11EdgeS005G001082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082E2AtanH0 = N3.frac (162518283165825083517398403412543443494646420944298790338789258612821913080839894235646481020097544942986780447473319158163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d24a7453ed0350a
  have hBridge7 : q11EdgeS005G001082E2AtanP6 = N3.frac (2367355429011642699088259334747296964140352390411204671645014931301761132995307865899140153866819130184400550068654143847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88ce321db74ed8fb
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-60421099255 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-60421099255 : Int) * (162518283165825083517398403412543443494646420944298790338789258612821913080839894235646481020097544942986780447473319158163 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (-9819533317914512995173393451967818111389515461005988037436420871173176425896410088375698388806787412782027577569678730819659666468565 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanH0) = N3.frac (-9819533317914512995173393451967818111389515461005988037436420871173176425896410088375698388806787412782027577569678730819659666468565) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G001082E2AtanDown) = N3.frac (60421099255) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-60421099255) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (60421099255 : Int) * (2367355429011642699088259334747296964140352390411204671645014931301761132995307865899140153866819130184400550068654143847900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (143038217348175570072207815269946700213284407531711907729583131290140715773010752014774177055943050716004432088374749089701037125306396484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G001082E2AtanDown) * q11EdgeS005G001082E2AtanP6) = N3.frac (143038217348175570072207815269946700213284407531711907729583131290140715773010752014774177055943050716004432088374749089701037125306396484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (143038217348175570072207815269946700213284407531711907729583131290140715773010752014774177055943050716004432088374749089701037125306396484375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (143038217348175570072207815269946700213284407531711907729583131290140715773010752014774177055943050716004432088374749089701037125306396484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G001082E2AtanDown) * q11EdgeS005G001082E2AtanP6) / (13 : Rat)) = N3.frac (143038217348175570072207815269946700213284407531711907729583131290140715773010752014774177055943050716004432088374749089701037125306396484375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt33 : ((-9819533317914512995173393451967818111389515461005988037436420871173176425896410088375698388806787412782027577569678730819659666468565 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (143038217348175570072207815269946700213284407531711907729583131290140715773010752014774177055943050716004432088374749089701037125306396484375 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (-154324135739708510511662222079058269414016418885261109348654282792334931979918319332553423019612109014011572495270198948901948155267006541415810532367378162345 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanH0) - (((-q11EdgeS005G001082E2AtanDown) * q11EdgeS005G001082E2AtanP6) / (13 : Rat))) = N3.frac (-154324135739708510511662222079058269414016418885261109348654282792334931979918319332553423019612109014011572495270198948901948155267006541415810532367378162345) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt38 : ((-9819533317914512995173393451967818111389515461005988037436420871173176425896410088375698388806787412782027577569678730819659666468565 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (143038217348175570072207815269946700213284407531711907729583131290140715773010752014774177055943050716004432088374749089701037125306396484375 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (-154324135739708492488846836208936440315831694871976882474818933796634558052443776774823235620257355152465263446445808732343505020048621239085132743761421131095 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanH0) + (((-q11EdgeS005G001082E2AtanDown) * q11EdgeS005G001082E2AtanP6) / (13 : Rat))) = N3.frac (-154324135739708492488846836208936440315831694871976882474818933796634558052443776774823235620257355152465263446445808732343505020048621239085132743761421131095) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-30210549627 : Int) * 1099511627776 - (-60421099255 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G001082E2AtanUp - q11EdgeS005G001082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt48 : ((-154324135739708492488846836208936440315831694871976882474818933796634558052443776774823235620257355152465263446445808732343505020048621239085132743761421131095 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (-154324135737151780426138038571434912184631091667568780595976322424080908502510597320729847577378824454056263522065910475755072995897249347003795638095569476951 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanH0) + (((-q11EdgeS005G001082E2AtanDown) * q11EdgeS005G001082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G001082E2AtanUp - q11EdgeS005G001082E2AtanDown)) = N3.frac (-154324135737151780426138038571434912184631091667568780595976322424080908502510597320729847577378824454056263522065910475755072995897249347003795638095569476951) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G001082E2AtanSeries.lo = N3.frac (-154324135739708510511662222079058269414016418885261109348654282792334931979918319332553423019612109014011572495270198948901948155267006541415810532367378162345) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fe04790695f4da2
  have hBridge53 : q11EdgeS005G001082E2AtanSeries.hi = N3.frac (-154324135737151780426138038571434912184631091667568780595976322424080908502510597320729847577378824454056263522065910475755072995897249347003795638095569476951) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5779a19af76479b
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt56 : (-154324135739708510511662222079058269414016418885261109348654282792334931979918319332553423019612109014011572495270198948901948155267006541415810532367378162345 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (-154324135739708510511662222079058269414016418885261109348654282792334931979918319332553423019612109014011572495270198948901948155267006541415810532367378162345 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanH0) - (((-q11EdgeS005G001082E2AtanDown) * q11EdgeS005G001082E2AtanP6) / (13 : Rat))) = q11EdgeS005G001082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt60 : (-154324135737151780426138038571434912184631091667568780595976322424080908502510597320729847577378824454056263522065910475755072995897249347003795638095569476951 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (-154324135737151780426138038571434912184631091667568780595976322424080908502510597320729847577378824454056263522065910475755072995897249347003795638095569476951 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G001082E2AtanDown * q11EdgeS005G001082E2AtanH0) + (((-q11EdgeS005G001082E2AtanDown) * q11EdgeS005G001082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G001082E2AtanUp - q11EdgeS005G001082E2AtanDown)) = q11EdgeS005G001082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0002c47dc6c76759 : q11EdgeS005G001082E2AtanShifted.lo = N3.frac (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e68bc38135e4b33 : q11EdgeS005G001082E2AtanShifted.hi = N3.frac (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanShifted_exact : atanS q11EdgeS005G001082E2AtanReduced = q11EdgeS005G001082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082E2AtanReduced q11EdgeS005G001082E2AtanRatio q11EdgeS005G001082E2AtanIndex q11EdgeS005G001082E2AtanSeries q11EdgeS005G001082E2AtanShifted
    q11EdgeS005G001082E2AtanIndex_exact q11EdgeS005G001082E2AtanRatio_exact q11EdgeS005G001082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082E2AtanSeries.lo = N3.frac (-154324135739708510511662222079058269414016418885261109348654282792334931979918319332553423019612109014011572495270198948901948155267006541415810532367378162345) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fe04790695f4da2
  have hBridge9 : q11EdgeS005G001082E2AtanSeries.hi = N3.frac (-154324135737151780426138038571434912184631091667568780595976322424080908502510597320729847577378824454056263522065910475755072995897249347003795638095569476951) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5779a19af76479b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (-154324135739708510511662222079058269414016418885261109348654282792334931979918319332553423019612109014011572495270198948901948155267006541415810532367378162345 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G001082E2AtanSeries.lo) = N3.frac (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (-154324135737151780426138038571434912184631091667568780595976322424080908502510597320729847577378824454056263522065910475755072995897249347003795638095569476951 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G001082E2AtanSeries.hi) = N3.frac (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082E2AtanShifted.lo = N3.frac (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0002c47dc6c76759
  have hBridge21 : q11EdgeS005G001082E2AtanShifted.hi = N3.frac (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e68bc38135e4b33
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G001082E2AtanSeries.lo) = q11EdgeS005G001082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G001082E2AtanSeries.hi) = q11EdgeS005G001082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0a3535b9c1a318c4 : q11EdgeS005G001082E2AtanPositive.lo = N3.frac (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cac9c827cb79386 : q11EdgeS005G001082E2AtanPositive.hi = N3.frac (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082E2AtanPositive_exact : atanP q11EdgeS005G001082E2AtanMagnitude = q11EdgeS005G001082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082E2AtanMagnitude q11EdgeS005G001082E2AtanReduced q11EdgeS005G001082E2AtanShifted q11EdgeS005G001082E2AtanPositive
    q11EdgeS005G001082E2AtanReduced_exact q11EdgeS005G001082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082E2AtanMagnitude = N3.frac (3584739110236735954759) (8276051446850000000000) := by simp only [q11EdgeS005G001082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3584739110236735954759 : Int) * 1 ≤ (1 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G001082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082E2AtanShifted.lo = N3.frac (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0002c47dc6c76759
  have hBridge10 : q11EdgeS005G001082E2AtanShifted.hi = N3.frac (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e68bc38135e4b33
  have hBridge11 : q11EdgeS005G001082E2AtanPositive.lo = N3.frac (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a3535b9c1a318c4
  have hBridge12 : q11EdgeS005G001082E2AtanPositive.hi = N3.frac (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cac9c827cb79386
  have hInt13 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G001082E2AtanShifted.lo = q11EdgeS005G001082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt19 : (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G001082E2AtanShifted.hi = q11EdgeS005G001082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G001082E2AtanValue_exact : atanI q11EdgeS005G001082E2AtanArgument = q11EdgeS005G001082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082E2AtanArgument q11EdgeS005G001082E2AtanMagnitude q11EdgeS005G001082E2AtanPositive q11EdgeS005G001082E2AtanValue
    q11EdgeS005G001082E2AtanMagnitude_exact q11EdgeS005G001082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082E2AtanArgument = N3.frac (-3584739110236735954759) (8276051446850000000000) := by simp only [q11EdgeS005G001082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3584739110236735954759 : Int) * 1 < (0 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G001082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082E2AtanPositive.lo = N3.frac (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a3535b9c1a318c4
  have hBridge10 : q11EdgeS005G001082E2AtanPositive.hi = N3.frac (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cac9c827cb79386
  have hBridge11 : (-q11EdgeS005G001082E2AtanPositive.hi) = N3.frac (-109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt13 : (-449425547869 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (-109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 266135982747429596350955899599676235524261694879938359046702368861406282341711242419756634832861898981439557864350345792754460116588136812859094935692789061269856703326715904 rfl
  have hInt14 : (-109582111313213767235393479924111732055115086111234153680139584185775226209315606511735393186029918651235405852354969517408999139281793810758084678424481080976677043998943321 : Int) * 1099511627776 < ((-449425547869 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1954708039264422803124336570504135042281288690988647211979194185667075583831603625183185728629651489218061565696824022900433194519876878208511473877105338730143296673284095 rfl
  have hBridge15 : (rdn (-q11EdgeS005G001082E2AtanPositive.hi)) = N3.frac (-449425547869) 1099511627776 := root129_rdn_cert (-449425547869 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G001082E2AtanPositive.lo) = N3.frac (-547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((-449425547867 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (-547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1330689364356825167921564167236186176215996870594792025446977378998611905803438694759667793043218502264874331983058853764690539213650108456715407256583134879600711195575713791 rfl
  have hInt19 : (-547910556564849692267353161763957497409140181420716514595942808221898903338450650853221159495597102681674324094931836630562071235576102096231688332213685077966094978474210883 : Int) * 1099511627776 ≤ (-449425547867 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9764089576644927848837013614715676616718047259843005846430436236754883824275535465031309764239250088413765167176995313583927341889959998622624791266337120399288804424286208 rfl
  have hBridge20 : (rup (-q11EdgeS005G001082E2AtanPositive.lo)) = N3.frac (-449425547867) 1099511627776 := root129_rup_cert (-449425547867 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G001082E2AtanValue.lo = N3.frac (-449425547869) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G001082E2AtanValue.hi = N3.frac (-449425547867) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-449425547869 : Int) * 1099511627776 = (-449425547869 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G001082E2AtanPositive.hi)) = q11EdgeS005G001082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-449425547867 : Int) * 1099511627776 = (-449425547867 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G001082E2AtanPositive.lo)) = q11EdgeS005G001082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G001082E2 : EV := ⟨⟨((-58647040537 : Rat) / 1099511627776), ((-58647040377 : Rat) / 1099511627776)⟩, ⟨((372928681955 : Rat) / 2199023255552), ((93232170655 : Rat) / 549755813888)⟩, ⟨((-449425547869 : Rat) / 1099511627776), ((-449425547867 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G001082E2AtU_exact : edge q11EdgeS005G001082E2U q11EdgeS005G001082Y = q11EdgeS005G001082E2 := by
  refine q11Edge082_exact q11EdgeS005G001082E2U q11EdgeS005G001082Y q11EdgeS005G001082E2LogArgument q11EdgeS005G001082E2AtanArgument q11EdgeS005G001082E2LogValue q11EdgeS005G001082E2AtanValue q11EdgeS005G001082E2
    q11EdgeS005G001082E2LogArgument_exact q11EdgeS005G001082E2AtanArgument_exact q11EdgeS005G001082E2LogValue_exact q11EdgeS005G001082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082E2U = N3.frac (-3584739110236735954759) (7612193800686790045000) := by simp only [q11EdgeS005G001082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (7612193800686790045000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-3584739110236735954759 : Int) * 1 < (0 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge19 : q11EdgeS005G001082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082E2LogValue.lo = N3.frac (372928681955) (1099511627776) := by simp only [q11EdgeS005G001082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082E2LogValue.hi = N3.frac (93232170655) (274877906944) := by simp only [q11EdgeS005G001082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (372928681955 : Int) * (2199023255552 : Int) = (372928681955 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.lo) = N3.frac (372928681955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (93232170655 : Int) * (549755813888 : Int) = (93232170655 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.hi) = N3.frac (93232170655) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082E2AtanValue.lo = N3.frac (-449425547869) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082E2AtanValue.hi = N3.frac (-449425547867) (1099511627776) := by simp only [q11EdgeS005G001082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((93232170655 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-456523643233 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.hi) - (1 : Rat)) = N3.frac (-456523643233) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3584739110236735954759 : Int) * (-456523643233 : Int) * (4184847798369754314559151144960000 : Int) = (1636518158645097503180821344495847 : Int) * 7612193800686790045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.hi) - (1 : Rat))) = N3.frac (1636518158645097503180821344495847) (4184847798369754314559151144960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (-449425547869 : Int) * (13077649369905482232997347328 : Int) = (-5811670243269674037910390625 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082E2AtanValue.lo) = N3.frac (-5811670243269674037910390625) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1636518158645097503180821344495847 : Int) * 13077649369905482232997347328 + (-5811670243269674037910390625 : Int) * 4184847798369754314559151144960000) * (4184847798369754314559151144960000 : Int) = (-223216319201198188950503655504153 : Int) * 4184847798369754314559151144960000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082E2AtanValue.lo)) = N3.frac (-223216319201198188950503655504153) (4184847798369754314559151144960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((372928681955 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1826094573597 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1826094573597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3584739110236735954759 : Int) * (-1826094573597 : Int) * (16739391193479017258236604579840000 : Int) = (6546072636964241521030714787898123 : Int) * 7612193800686790045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.lo) - (1 : Rat))) = N3.frac (6546072636964241521030714787898123) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (-449425547867 : Int) * (13077649369905482232997347328 : Int) = (-5811670243243811377138984375 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082E2AtanValue.hi) = N3.frac (-5811670243243811377138984375) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((6546072636964241521030714787898123 : Int) * 13077649369905482232997347328 + (-5811670243243811377138984375 : Int) * 16739391193479017258236604579840000) * (16739391193479017258236604579840000 : Int) = (-892865274387837041707185212101877 : Int) * 16739391193479017258236604579840000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082E2AtanValue.hi)) = N3.frac (-892865274387837041707185212101877) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4184847798369754314559151144960000 : Nat) := by decide +kernel
  have hInt79 : (-58647040537 : Int) * 4184847798369754314559151144960000 ≤ (-223216319201198188950503655504153 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-223216319201198188950503655504153 : Int) * 1099511627776 < ((-58647040537 : Int)+1) * 4184847798369754314559151144960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082E2AtanValue.lo))) = N3.frac (-58647040537) 1099511627776 := root129_rdn_cert (-58647040537 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (16739391193479017258236604579840000 : Nat) := by decide +kernel
  have hInt83 : ((-58647040377 : Int)-1) * 16739391193479017258236604579840000 < (-892865274387837041707185212101877 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-892865274387837041707185212101877 : Int) * 1099511627776 ≤ (-58647040377 : Int) * 16739391193479017258236604579840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082E2AtanValue.hi))) = N3.frac (-58647040377) 1099511627776 := root129_rup_cert (-58647040377 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082E2.g.lo = N3.frac (-58647040537) (1099511627776) := by simp only [q11EdgeS005G001082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-58647040537 : Int) * 1099511627776 = (-58647040537 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082E2AtanValue.lo))) = q11EdgeS005G001082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082E2.g.hi = N3.frac (-58647040377) (1099511627776) := by simp only [q11EdgeS005G001082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-58647040377 : Int) * 1099511627776 = (-58647040377 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082E2AtanValue.hi))) = q11EdgeS005G001082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082E2.l.lo = N3.frac (372928681955) (2199023255552) := by simp only [q11EdgeS005G001082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (372928681955 : Int) * 2199023255552 = (372928681955 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.lo) = q11EdgeS005G001082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082E2.l.hi = N3.frac (93232170655) (549755813888) := by simp only [q11EdgeS005G001082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (93232170655 : Int) * 549755813888 = (93232170655 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082E2LogValue.hi) = q11EdgeS005G001082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082E2.a.lo = N3.frac (-449425547869) (1099511627776) := by simp only [q11EdgeS005G001082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-449425547869 : Int) * 1099511627776 = (-449425547869 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082E2AtanValue.lo = q11EdgeS005G001082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082E2.a.hi = N3.frac (-449425547867) (1099511627776) := by simp only [q11EdgeS005G001082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-449425547867 : Int) * 1099511627776 = (-449425547867 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082E2AtanValue.hi = q11EdgeS005G001082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082E2_exact : edge (q11EdgeS005G001082X - 2) q11EdgeS005G001082Y = q11EdgeS005G001082E2 := by
  rw [q11EdgeS005G001082E2U_exact]
  exact q11EdgeS005G001082E2AtU_exact

end Li2Lean.P0.Q11Data
end
