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

def q11EdgeS005G001082P02U : Rat := ((7833551590793449112741 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082P02LogArgument : Rat := ((129857558076530555592944761110889480128533081 : Rat) / 57945494459214397845373122565911102025000000)
def q11EdgeS005G001082P02AtanArgument : Rat := ((7833551590793449112741 : Rat) / 8276051446850000000000)
theorem q11EdgeS005G001082P02U_exact : q11EdgeS005G001082X - pinnedEdge 2 = q11EdgeS005G001082P02U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 32 - (16 : Int) * 7612193800686790045000) * (7612193800686790045000 : Int) = (7833551590793449112741 : Int) * 7612193800686790045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X - pinnedEdge 2) = N3.frac (7833551590793449112741) (7612193800686790045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082P02U = N3.frac (7833551590793449112741) (7612193800686790045000) := by simp only [q11EdgeS005G001082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7833551590793449112741 : Int) * 7612193800686790045000 = (7833551590793449112741 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X - pinnedEdge 2) = q11EdgeS005G001082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082P02LogArgument_exact : q11EdgeS005G001082P02U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082P02LogArgument := by
  have hBridge1 : q11EdgeS005G001082P02U = N3.frac (7833551590793449112741) (7612193800686790045000) := by simp only [q11EdgeS005G001082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7833551590793449112741 : Int) * (7833551590793449112741 : Int) * (57945494459214397845373122565911102025000000 : Int) = (61364530525622577218022261110889480128533081 : Int) * 7612193800686790045000 * 7612193800686790045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P02U * q11EdgeS005G001082P02U) = N3.frac (61364530525622577218022261110889480128533081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02U ^ 2) = (q11EdgeS005G001082P02U * q11EdgeS005G001082P02U) := pow_two q11EdgeS005G001082P02U
  have hBridge8 : (q11EdgeS005G001082P02U ^ 2) = N3.frac (61364530525622577218022261110889480128533081) (57945494459214397845373122565911102025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((61364530525622577218022261110889480128533081 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 57945494459214397845373122565911102025000000) * (57945494459214397845373122565911102025000000 : Int) = (129857558076530555592944761110889480128533081 : Int) * 57945494459214397845373122565911102025000000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082P02U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (129857558076530555592944761110889480128533081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082P02LogArgument = N3.frac (129857558076530555592944761110889480128533081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (129857558076530555592944761110889480128533081 : Int) * 57945494459214397845373122565911102025000000 = (129857558076530555592944761110889480128533081 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082P02U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082P02AtanArgument_exact : q11EdgeS005G001082P02U / q11EdgeS005G001082Y = q11EdgeS005G001082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G001082P02U = N3.frac (7833551590793449112741) (7612193800686790045000) := by simp only [q11EdgeS005G001082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7833551590793449112741 : Int) * 1522438760137358009 * (8276051446850000000000 : Int) = (7833551590793449112741 : Int) * 7612193800686790045000 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P02U / q11EdgeS005G001082Y) = N3.frac (7833551590793449112741) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082P02AtanArgument = N3.frac (7833551590793449112741) (8276051446850000000000) := by simp only [q11EdgeS005G001082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7833551590793449112741 : Int) * 8276051446850000000000 = (7833551590793449112741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P02U / q11EdgeS005G001082Y) = q11EdgeS005G001082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082P02LogK : Int := 1
def q11EdgeS005G001082P02LogDown : Rat := ((1232018954987 : Rat) / 1099511627776)
def q11EdgeS005G001082P02LogUp : Rat := ((308004738747 : Rat) / 274877906944)
def q11EdgeS005G001082P02LogY : Rat := ((132507327211 : Rat) / 2331530582763)
theorem q11EdgeS005G001082P02LogK_exact : logRed q11EdgeS005G001082P02LogArgument = q11EdgeS005G001082P02LogK := by
  have hBridge1 : q11EdgeS005G001082P02LogArgument = N3.frac (129857558076530555592944761110889480128533081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57945494459214397845373122565911102025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-26636311923597892883183492929824460446198679 : Int) * 129857558076530555592944761110889480128533081 + (59692758770016222830261802309807665760706998 : Int) * 57945494459214397845373122565911102025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082P02LogArgument.num = (129857558076530555592944761110889480128533081 : Int) ∧ q11EdgeS005G001082P02LogArgument.den = (57945494459214397845373122565911102025000000 : Nat) := N3.canonical hInt2 (-26636311923597892883183492929824460446198679) (59692758770016222830261802309807665760706998) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 129857558076530555592944761110889480128533081 := by decide +kernel
  have hInt6 : (129857558076530555592944761110889480128533081 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 129857558076530555592944761110889480128533081 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 57945494459214397845373122565911102025000000 := by decide +kernel
  have hInt9 : (57945494459214397845373122565911102025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 57945494459214397845373122565911102025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (115890988918428795690746245131822204050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (129857558076530555592944761110889480128533081 : Int) * 1 * (115890988918428795690746245131822204050000000 : Int) = (129857558076530555592944761110889480128533081 : Int) * 57945494459214397845373122565911102025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P02LogArgument / pow2z (1 : Int)) = N3.frac (129857558076530555592944761110889480128533081) (115890988918428795690746245131822204050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (115890988918428795690746245131822204050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (129857558076530555592944761110889480128533081 : Int) * 3 ≤ (4 : Int) * 115890988918428795690746245131822204050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G001082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (115890988918428795690746245131822204050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 115890988918428795690746245131822204050000000 ≤ (129857558076530555592944761110889480128533081 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G001082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 129857558076530555592944761110889480128533081 : Int) - (Nat.log2 57945494459214397845373122565911102025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G001082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G001082P02LogDown_exact : rdn (q11EdgeS005G001082P02LogArgument / pow2z q11EdgeS005G001082P02LogK) = q11EdgeS005G001082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P02LogArgument = N3.frac (129857558076530555592944761110889480128533081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115890988918428795690746245131822204050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (129857558076530555592944761110889480128533081 : Int) * 1 * (115890988918428795690746245131822204050000000 : Int) = (129857558076530555592944761110889480128533081 : Int) * 57945494459214397845373122565911102025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P02LogArgument / pow2z q11EdgeS005G001082P02LogK) = N3.frac (129857558076530555592944761110889480128533081) (115890988918428795690746245131822204050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (115890988918428795690746245131822204050000000 : Nat) := by decide +kernel
  have hInt17 : (1232018954987 : Int) * 115890988918428795690746245131822204050000000 ≤ (129857558076530555592944761110889480128533081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (129857558076530555592944761110889480128533081 : Int) * 1099511627776 < ((1232018954987 : Int)+1) * 115890988918428795690746245131822204050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082P02LogArgument / pow2z q11EdgeS005G001082P02LogK)) = N3.frac (1232018954987) 1099511627776 := root129_rdn_cert (1232018954987 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P02LogDown = N3.frac (1232018954987) (1099511627776) := by simp only [q11EdgeS005G001082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1232018954987 : Int) * 1099511627776 = (1232018954987 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082P02LogArgument / pow2z q11EdgeS005G001082P02LogK)) = q11EdgeS005G001082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P02LogUp_exact : rup (q11EdgeS005G001082P02LogArgument / pow2z q11EdgeS005G001082P02LogK) = q11EdgeS005G001082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P02LogArgument = N3.frac (129857558076530555592944761110889480128533081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115890988918428795690746245131822204050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (129857558076530555592944761110889480128533081 : Int) * 1 * (115890988918428795690746245131822204050000000 : Int) = (129857558076530555592944761110889480128533081 : Int) * 57945494459214397845373122565911102025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P02LogArgument / pow2z q11EdgeS005G001082P02LogK) = N3.frac (129857558076530555592944761110889480128533081) (115890988918428795690746245131822204050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (115890988918428795690746245131822204050000000 : Nat) := by decide +kernel
  have hInt17 : ((1232018954988 : Int)-1) * 115890988918428795690746245131822204050000000 < (129857558076530555592944761110889480128533081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (129857558076530555592944761110889480128533081 : Int) * 1099511627776 ≤ (1232018954988 : Int) * 115890988918428795690746245131822204050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082P02LogArgument / pow2z q11EdgeS005G001082P02LogK)) = N3.frac (1232018954988) 1099511627776 := root129_rup_cert (1232018954988 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P02LogUp = N3.frac (308004738747) (274877906944) := by simp only [q11EdgeS005G001082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1232018954988 : Int) * 274877906944 = (308004738747 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082P02LogArgument / pow2z q11EdgeS005G001082P02LogK)) = q11EdgeS005G001082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P02LogY_exact : logCoordinate q11EdgeS005G001082P02LogDown = q11EdgeS005G001082P02LogY := by
  have hBridge1 : q11EdgeS005G001082P02LogDown = N3.frac (1232018954987) (1099511627776) := by simp only [q11EdgeS005G001082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1232018954987 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (132507327211 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082P02LogDown - (1 : Rat)) = N3.frac (132507327211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1232018954987 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2331530582763 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P02LogDown + (1 : Rat)) = N3.frac (2331530582763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (132507327211 : Int) * 1099511627776 * (2331530582763 : Int) = (132507327211 : Int) * 1099511627776 * (2331530582763 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082P02LogDown - (1 : Rat)) / (q11EdgeS005G001082P02LogDown + (1 : Rat))) = N3.frac (132507327211) (2331530582763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082P02LogDown = ((q11EdgeS005G001082P02LogDown - (1 : Rat)) / (q11EdgeS005G001082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082P02LogDown = N3.frac (132507327211) (2331530582763) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (132507327211 : Int) * 2331530582763 = (132507327211 : Int) * 2331530582763 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082P02LogDown = q11EdgeS005G001082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082P02LogH0 : Rat := ((87120596520516188612036036771711258130962020677588699640279840636082824237117019769702075008482889576029308866330417982168188 : Rat) / 87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565)
def q11EdgeS005G001082P02LogH1 : Rat := ((5346774811172241457889266799028087957877077927423890552045187544422745716550231533593350339865244863 : Rat) / 16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885)
def q11EdgeS005G001082P02LogH2 : Rat := ((590366167603014424300948974382482730108394608199616825446622266918916605408 : Rat) / 2945019221455593248727553254382973277035447190544521194695464523447325628165)
def q11EdgeS005G001082P02LogH3 : Rat := ((108624661481318892687211450786970945874341677709485 : Rat) / 758462191186598596182598294550281633162250356254399)
def q11EdgeS005G001082P02LogH4 : Rat := ((2220533598808605389229724 : Rat) / 19932127813983639439951953)
def q11EdgeS005G001082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P02LogP1 : Rat := ((17558191764603021038521 : Rat) / 5436034858359174392714169)
def q11EdgeS005G001082P02LogP2 : Rat := ((308290098042573349760519932254986945365867441 : Rat) / 29550474981296049201919414073387596097230533360561)
def q11EdgeS005G001082P02LogP3 : Rat := ((5413016660559769326218425937521256228243814462457778796577840694761 : Rat) / 160637412079395995385139268420889451474660755847882974256116246733490488809)
def q11EdgeS005G001082P02LogP4 : Rat := ((95042784551099488341530423001518135324214238269938383272952603007683891244974474383888481 : Rat) / 873230571620203739430016970637596034779362667535222172619095346052101874220522620291165548030234721)
def q11EdgeS005G001082P02LogP5 : Rat := ((1668779436990054271986805160552793290759147800085588814970464944307812541648686290758846628553779027442869176601 : Rat) / 4746911826712335124864654641046866586746631997782102435953699676911143174735392538070174258016551849173732379803669332461849)
def q11EdgeS005G001082P02LogP6 : Rat := ((29300749367497636977467970496132388690927153763762526444993481748285424332290592158180469556200865209841974918552888044033875172847121 : Rat) / 25804378159565678449969154760607072454007624444183323999612411335891747402678152795633047902412554039050952130612915535027453410940479201265754238481)
theorem q11EdgeS005G001082P02LogH6_exact : hsum (q11EdgeS005G001082P02LogY ^ 2) 6 0 = q11EdgeS005G001082P02LogH6 := by
  have hBridge1 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge8 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082P02LogH5_exact : hsum (q11EdgeS005G001082P02LogY ^ 2) 5 1 = q11EdgeS005G001082P02LogH5 := by
  have hBridge1 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge8 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17558191764603021038521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5436034858359174392714169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH6)) = q11EdgeS005G001082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P02LogY ^ 2) 5 0 q11EdgeS005G001082P02LogH6 q11EdgeS005G001082P02LogH5 q11EdgeS005G001082P02LogH6_exact hBridge32
theorem q11EdgeS005G001082P02LogH4_exact : hsum (q11EdgeS005G001082P02LogY ^ 2) 4 2 = q11EdgeS005G001082P02LogH4 := by
  have hBridge1 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge8 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P02LogH4 = N3.frac (2220533598808605389229724) (19932127813983639439951953) := by simp only [q11EdgeS005G001082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59796383441950918319855859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17558191764603021038521 : Int) * (1 : Int) * (59796383441950918319855859 : Int) = (17558191764603021038521 : Int) * 5436034858359174392714169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH5) = N3.frac (17558191764603021038521) (59796383441950918319855859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59796383441950918319855859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19932127813983639439951953 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59796383441950918319855859 + (17558191764603021038521 : Int) * 9) * (19932127813983639439951953 : Int) = (2220533598808605389229724 : Int) * 9 * 59796383441950918319855859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH5)) = N3.frac (2220533598808605389229724) (19932127813983639439951953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19932127813983639439951953 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19932127813983639439951953 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2220533598808605389229724 : Int) * 19932127813983639439951953 = (2220533598808605389229724 : Int) * 19932127813983639439951953 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH5)) = q11EdgeS005G001082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P02LogY ^ 2) 4 1 q11EdgeS005G001082P02LogH5 q11EdgeS005G001082P02LogH4 q11EdgeS005G001082P02LogH5_exact hBridge32
theorem q11EdgeS005G001082P02LogH3_exact : hsum (q11EdgeS005G001082P02LogY ^ 2) 3 3 = q11EdgeS005G001082P02LogH3 := by
  have hBridge1 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge8 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P02LogH3 = N3.frac (108624661481318892687211450786970945874341677709485) (758462191186598596182598294550281633162250356254399) := by simp only [q11EdgeS005G001082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P02LogH4 = N3.frac (2220533598808605389229724) (19932127813983639439951953) := by simp only [q11EdgeS005G001082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19932127813983639439951953 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (108351741598085513740371184935754519023178622322057 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17558191764603021038521 : Int) * (2220533598808605389229724 : Int) * (108351741598085513740371184935754519023178622322057 : Int) = (38988554747625563834323693030918121594722198204 : Int) * 5436034858359174392714169 * 19932127813983639439951953 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH4) = N3.frac (38988554747625563834323693030918121594722198204) (108351741598085513740371184935754519023178622322057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (108351741598085513740371184935754519023178622322057 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (758462191186598596182598294550281633162250356254399 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 108351741598085513740371184935754519023178622322057 + (38988554747625563834323693030918121594722198204 : Int) * 7) * (758462191186598596182598294550281633162250356254399 : Int) = (108624661481318892687211450786970945874341677709485 : Int) * 7 * 108351741598085513740371184935754519023178622322057 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH4)) = N3.frac (108624661481318892687211450786970945874341677709485) (758462191186598596182598294550281633162250356254399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (758462191186598596182598294550281633162250356254399 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (758462191186598596182598294550281633162250356254399 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (108624661481318892687211450786970945874341677709485 : Int) * 758462191186598596182598294550281633162250356254399 = (108624661481318892687211450786970945874341677709485 : Int) * 758462191186598596182598294550281633162250356254399 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH4)) = q11EdgeS005G001082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P02LogY ^ 2) 3 2 q11EdgeS005G001082P02LogH4 q11EdgeS005G001082P02LogH3 q11EdgeS005G001082P02LogH4_exact hBridge32
theorem q11EdgeS005G001082P02LogH2_exact : hsum (q11EdgeS005G001082P02LogY ^ 2) 2 4 = q11EdgeS005G001082P02LogH2 := by
  have hBridge1 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge8 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P02LogH2 = N3.frac (590366167603014424300948974382482730108394608199616825446622266918916605408) (2945019221455593248727553254382973277035447190544521194695464523447325628165) := by simp only [q11EdgeS005G001082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P02LogH3 = N3.frac (108624661481318892687211450786970945874341677709485) (758462191186598596182598294550281633162250356254399) := by simp only [q11EdgeS005G001082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (758462191186598596182598294550281633162250356254399 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (589003844291118649745510650876594655407089438108904238939092904689465125633 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17558191764603021038521 : Int) * (108624661481318892687211450786970945874341677709485 : Int) * (589003844291118649745510650876594655407089438108904238939092904689465125633 : Int) = (272464662379154911087664701177614940261034018142517301505872445890295955 : Int) * 5436034858359174392714169 * 758462191186598596182598294550281633162250356254399 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH3) = N3.frac (272464662379154911087664701177614940261034018142517301505872445890295955) (589003844291118649745510650876594655407089438108904238939092904689465125633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (589003844291118649745510650876594655407089438108904238939092904689465125633 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2945019221455593248727553254382973277035447190544521194695464523447325628165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 589003844291118649745510650876594655407089438108904238939092904689465125633 + (272464662379154911087664701177614940261034018142517301505872445890295955 : Int) * 5) * (2945019221455593248727553254382973277035447190544521194695464523447325628165 : Int) = (590366167603014424300948974382482730108394608199616825446622266918916605408 : Int) * 5 * 589003844291118649745510650876594655407089438108904238939092904689465125633 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH3)) = N3.frac (590366167603014424300948974382482730108394608199616825446622266918916605408) (2945019221455593248727553254382973277035447190544521194695464523447325628165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2945019221455593248727553254382973277035447190544521194695464523447325628165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2945019221455593248727553254382973277035447190544521194695464523447325628165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (590366167603014424300948974382482730108394608199616825446622266918916605408 : Int) * 2945019221455593248727553254382973277035447190544521194695464523447325628165 = (590366167603014424300948974382482730108394608199616825446622266918916605408 : Int) * 2945019221455593248727553254382973277035447190544521194695464523447325628165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH3)) = q11EdgeS005G001082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P02LogY ^ 2) 2 3 q11EdgeS005G001082P02LogH3 q11EdgeS005G001082P02LogH2 q11EdgeS005G001082P02LogH3_exact hBridge32
theorem q11EdgeS005G001082P02LogH1_exact : hsum (q11EdgeS005G001082P02LogY ^ 2) 1 5 = q11EdgeS005G001082P02LogH1 := by
  have hBridge1 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge8 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P02LogH1 = N3.frac (5346774811172241457889266799028087957877077927423890552045187544422745716550231533593350339865244863) (16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885) := by simp only [q11EdgeS005G001082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P02LogH2 = N3.frac (590366167603014424300948974382482730108394608199616825446622266918916605408) (2945019221455593248727553254382973277035447190544521194695464523447325628165) := by simp only [q11EdgeS005G001082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2945019221455593248727553254382973277035447190544521194695464523447325628165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17558191764603021038521 : Int) * (590366167603014424300948974382482730108394608199616825446622266918916605408 : Int) * (16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 : Int) = (10365762382107494705829756242778856447639403597532830484049318548789818535926631814005324124921568 : Int) * 5436034858359174392714169 * 2945019221455593248727553254382973277035447190544521194695464523447325628165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH2) = N3.frac (10365762382107494705829756242778856447639403597532830484049318548789818535926631814005324124921568) (16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 + (10365762382107494705829756242778856447639403597532830484049318548789818535926631814005324124921568 : Int) * 3) * (16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 : Int) = (5346774811172241457889266799028087957877077927423890552045187544422745716550231533593350339865244863 : Int) * 3 * 16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH2)) = N3.frac (5346774811172241457889266799028087957877077927423890552045187544422745716550231533593350339865244863) (16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5346774811172241457889266799028087957877077927423890552045187544422745716550231533593350339865244863 : Int) * 16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 = (5346774811172241457889266799028087957877077927423890552045187544422745716550231533593350339865244863 : Int) * 16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH2)) = q11EdgeS005G001082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P02LogY ^ 2) 1 4 q11EdgeS005G001082P02LogH2 q11EdgeS005G001082P02LogH1 q11EdgeS005G001082P02LogH2_exact hBridge32
theorem q11EdgeS005G001082P02LogH0_exact : hsum (q11EdgeS005G001082P02LogY ^ 2) 0 6 = q11EdgeS005G001082P02LogH0 := by
  have hBridge1 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge8 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P02LogH0 = N3.frac (87120596520516188612036036771711258130962020677588699640279840636082824237117019769702075008482889576029308866330417982168188) (87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565) := by simp only [q11EdgeS005G001082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P02LogH1 = N3.frac (5346774811172241457889266799028087957877077927423890552045187544422745716550231533593350339865244863) (16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885) := by simp only [q11EdgeS005G001082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17558191764603021038521 : Int) * (5346774811172241457889266799028087957877077927423890552045187544422745716550231533593350339865244863 : Int) * (87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 : Int) = (93879697456711322850701685852037373940434051583488314462013226045199366968156571748880278179439007844215236596480220367623 : Int) * 5436034858359174392714169 * 16009227146370401889550311128355927304288315571479073164683414677621867694042914705338035047220969885 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH1) = N3.frac (93879697456711322850701685852037373940434051583488314462013226045199366968156571748880278179439007844215236596480220367623) (87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 + (93879697456711322850701685852037373940434051583488314462013226045199366968156571748880278179439007844215236596480220367623 : Int) * 1) * (87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 : Int) = (87120596520516188612036036771711258130962020677588699640279840636082824237117019769702075008482889576029308866330417982168188 : Int) * 1 * 87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH1)) = N3.frac (87120596520516188612036036771711258130962020677588699640279840636082824237117019769702075008482889576029308866330417982168188) (87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (87120596520516188612036036771711258130962020677588699640279840636082824237117019769702075008482889576029308866330417982168188 : Int) * 87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 = (87120596520516188612036036771711258130962020677588699640279840636082824237117019769702075008482889576029308866330417982168188 : Int) * 87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P02LogY ^ 2) * q11EdgeS005G001082P02LogH1)) = q11EdgeS005G001082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P02LogY ^ 2) 0 5 q11EdgeS005G001082P02LogH1 q11EdgeS005G001082P02LogH0 q11EdgeS005G001082P02LogH1_exact hBridge32
theorem q11EdgeS005G001082P02LogP0_exact : (q11EdgeS005G001082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P02LogP0 := by
  have hBridge1 : q11EdgeS005G001082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082P02LogP1_exact : (q11EdgeS005G001082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P02LogP1 := by
  have hBridge1 : q11EdgeS005G001082P02LogP1 = N3.frac (17558191764603021038521) (5436034858359174392714169) := by simp only [q11EdgeS005G001082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge10 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (17558191764603021038521 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 1 * 5436034858359174392714169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P02LogP0 * (q11EdgeS005G001082P02LogY ^ 2)) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17558191764603021038521 : Int) * 5436034858359174392714169 = (17558191764603021038521 : Int) * 5436034858359174392714169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P02LogP0 * (q11EdgeS005G001082P02LogY ^ 2)) = q11EdgeS005G001082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P02LogY ^ 2) 0 q11EdgeS005G001082P02LogP0 q11EdgeS005G001082P02LogP1 q11EdgeS005G001082P02LogP0_exact hBridge19
theorem q11EdgeS005G001082P02LogP2_exact : (q11EdgeS005G001082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P02LogP2 := by
  have hBridge1 : q11EdgeS005G001082P02LogP2 = N3.frac (308290098042573349760519932254986945365867441) (29550474981296049201919414073387596097230533360561) := by simp only [q11EdgeS005G001082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P02LogP1 = N3.frac (17558191764603021038521) (5436034858359174392714169) := by simp only [q11EdgeS005G001082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge10 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge9.trans hBridge8
  have hInt11 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29550474981296049201919414073387596097230533360561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17558191764603021038521 : Int) * (17558191764603021038521 : Int) * (29550474981296049201919414073387596097230533360561 : Int) = (308290098042573349760519932254986945365867441 : Int) * 5436034858359174392714169 * 5436034858359174392714169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P02LogP1 * (q11EdgeS005G001082P02LogY ^ 2)) = N3.frac (308290098042573349760519932254986945365867441) (29550474981296049201919414073387596097230533360561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29550474981296049201919414073387596097230533360561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29550474981296049201919414073387596097230533360561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (308290098042573349760519932254986945365867441 : Int) * 29550474981296049201919414073387596097230533360561 = (308290098042573349760519932254986945365867441 : Int) * 29550474981296049201919414073387596097230533360561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P02LogP1 * (q11EdgeS005G001082P02LogY ^ 2)) = q11EdgeS005G001082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P02LogY ^ 2) 1 q11EdgeS005G001082P02LogP1 q11EdgeS005G001082P02LogP2 q11EdgeS005G001082P02LogP1_exact hBridge19
theorem q11EdgeS005G001082P02LogP3_exact : (q11EdgeS005G001082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P02LogP3 := by
  have hBridge1 : q11EdgeS005G001082P02LogP3 = N3.frac (5413016660559769326218425937521256228243814462457778796577840694761) (160637412079395995385139268420889451474660755847882974256116246733490488809) := by simp only [q11EdgeS005G001082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P02LogP2 = N3.frac (308290098042573349760519932254986945365867441) (29550474981296049201919414073387596097230533360561) := by simp only [q11EdgeS005G001082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge10 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge9.trans hBridge8
  have hInt11 : (29550474981296049201919414073387596097230533360561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (160637412079395995385139268420889451474660755847882974256116246733490488809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (308290098042573349760519932254986945365867441 : Int) * (17558191764603021038521 : Int) * (160637412079395995385139268420889451474660755847882974256116246733490488809 : Int) = (5413016660559769326218425937521256228243814462457778796577840694761 : Int) * 29550474981296049201919414073387596097230533360561 * 5436034858359174392714169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P02LogP2 * (q11EdgeS005G001082P02LogY ^ 2)) = N3.frac (5413016660559769326218425937521256228243814462457778796577840694761) (160637412079395995385139268420889451474660755847882974256116246733490488809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (160637412079395995385139268420889451474660755847882974256116246733490488809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (160637412079395995385139268420889451474660755847882974256116246733490488809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5413016660559769326218425937521256228243814462457778796577840694761 : Int) * 160637412079395995385139268420889451474660755847882974256116246733490488809 = (5413016660559769326218425937521256228243814462457778796577840694761 : Int) * 160637412079395995385139268420889451474660755847882974256116246733490488809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P02LogP2 * (q11EdgeS005G001082P02LogY ^ 2)) = q11EdgeS005G001082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P02LogY ^ 2) 2 q11EdgeS005G001082P02LogP2 q11EdgeS005G001082P02LogP3 q11EdgeS005G001082P02LogP2_exact hBridge19
theorem q11EdgeS005G001082P02LogP4_exact : (q11EdgeS005G001082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P02LogP4 := by
  have hBridge1 : q11EdgeS005G001082P02LogP4 = N3.frac (95042784551099488341530423001518135324214238269938383272952603007683891244974474383888481) (873230571620203739430016970637596034779362667535222172619095346052101874220522620291165548030234721) := by simp only [q11EdgeS005G001082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P02LogP3 = N3.frac (5413016660559769326218425937521256228243814462457778796577840694761) (160637412079395995385139268420889451474660755847882974256116246733490488809) := by simp only [q11EdgeS005G001082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge10 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge9.trans hBridge8
  have hInt11 : (160637412079395995385139268420889451474660755847882974256116246733490488809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (873230571620203739430016970637596034779362667535222172619095346052101874220522620291165548030234721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5413016660559769326218425937521256228243814462457778796577840694761 : Int) * (17558191764603021038521 : Int) * (873230571620203739430016970637596034779362667535222172619095346052101874220522620291165548030234721 : Int) = (95042784551099488341530423001518135324214238269938383272952603007683891244974474383888481 : Int) * 160637412079395995385139268420889451474660755847882974256116246733490488809 * 5436034858359174392714169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P02LogP3 * (q11EdgeS005G001082P02LogY ^ 2)) = N3.frac (95042784551099488341530423001518135324214238269938383272952603007683891244974474383888481) (873230571620203739430016970637596034779362667535222172619095346052101874220522620291165548030234721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (873230571620203739430016970637596034779362667535222172619095346052101874220522620291165548030234721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (873230571620203739430016970637596034779362667535222172619095346052101874220522620291165548030234721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (95042784551099488341530423001518135324214238269938383272952603007683891244974474383888481 : Int) * 873230571620203739430016970637596034779362667535222172619095346052101874220522620291165548030234721 = (95042784551099488341530423001518135324214238269938383272952603007683891244974474383888481 : Int) * 873230571620203739430016970637596034779362667535222172619095346052101874220522620291165548030234721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P02LogP3 * (q11EdgeS005G001082P02LogY ^ 2)) = q11EdgeS005G001082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P02LogY ^ 2) 3 q11EdgeS005G001082P02LogP3 q11EdgeS005G001082P02LogP4 q11EdgeS005G001082P02LogP3_exact hBridge19
theorem q11EdgeS005G001082P02LogP5_exact : (q11EdgeS005G001082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P02LogP5 := by
  have hBridge1 : q11EdgeS005G001082P02LogP5 = N3.frac (1668779436990054271986805160552793290759147800085588814970464944307812541648686290758846628553779027442869176601) (4746911826712335124864654641046866586746631997782102435953699676911143174735392538070174258016551849173732379803669332461849) := by simp only [q11EdgeS005G001082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P02LogP4 = N3.frac (95042784551099488341530423001518135324214238269938383272952603007683891244974474383888481) (873230571620203739430016970637596034779362667535222172619095346052101874220522620291165548030234721) := by simp only [q11EdgeS005G001082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge10 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge9.trans hBridge8
  have hInt11 : (873230571620203739430016970637596034779362667535222172619095346052101874220522620291165548030234721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4746911826712335124864654641046866586746631997782102435953699676911143174735392538070174258016551849173732379803669332461849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95042784551099488341530423001518135324214238269938383272952603007683891244974474383888481 : Int) * (17558191764603021038521 : Int) * (4746911826712335124864654641046866586746631997782102435953699676911143174735392538070174258016551849173732379803669332461849 : Int) = (1668779436990054271986805160552793290759147800085588814970464944307812541648686290758846628553779027442869176601 : Int) * 873230571620203739430016970637596034779362667535222172619095346052101874220522620291165548030234721 * 5436034858359174392714169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P02LogP4 * (q11EdgeS005G001082P02LogY ^ 2)) = N3.frac (1668779436990054271986805160552793290759147800085588814970464944307812541648686290758846628553779027442869176601) (4746911826712335124864654641046866586746631997782102435953699676911143174735392538070174258016551849173732379803669332461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4746911826712335124864654641046866586746631997782102435953699676911143174735392538070174258016551849173732379803669332461849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4746911826712335124864654641046866586746631997782102435953699676911143174735392538070174258016551849173732379803669332461849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1668779436990054271986805160552793290759147800085588814970464944307812541648686290758846628553779027442869176601 : Int) * 4746911826712335124864654641046866586746631997782102435953699676911143174735392538070174258016551849173732379803669332461849 = (1668779436990054271986805160552793290759147800085588814970464944307812541648686290758846628553779027442869176601 : Int) * 4746911826712335124864654641046866586746631997782102435953699676911143174735392538070174258016551849173732379803669332461849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P02LogP4 * (q11EdgeS005G001082P02LogY ^ 2)) = q11EdgeS005G001082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P02LogY ^ 2) 4 q11EdgeS005G001082P02LogP4 q11EdgeS005G001082P02LogP5 q11EdgeS005G001082P02LogP4_exact hBridge19
theorem q11EdgeS005G001082P02LogP6_exact : (q11EdgeS005G001082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P02LogP6 := by
  have hBridge1 : q11EdgeS005G001082P02LogP6 = N3.frac (29300749367497636977467970496132388690927153763762526444993481748285424332290592158180469556200865209841974918552888044033875172847121) (25804378159565678449969154760607072454007624444183323999612411335891747402678152795633047902412554039050952130612915535027453410940479201265754238481) := by simp only [q11EdgeS005G001082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P02LogP5 = N3.frac (1668779436990054271986805160552793290759147800085588814970464944307812541648686290758846628553779027442869176601) (4746911826712335124864654641046866586746631997782102435953699676911143174735392538070174258016551849173732379803669332461849) := by simp only [q11EdgeS005G001082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge10 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge9.trans hBridge8
  have hInt11 : (4746911826712335124864654641046866586746631997782102435953699676911143174735392538070174258016551849173732379803669332461849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25804378159565678449969154760607072454007624444183323999612411335891747402678152795633047902412554039050952130612915535027453410940479201265754238481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1668779436990054271986805160552793290759147800085588814970464944307812541648686290758846628553779027442869176601 : Int) * (17558191764603021038521 : Int) * (25804378159565678449969154760607072454007624444183323999612411335891747402678152795633047902412554039050952130612915535027453410940479201265754238481 : Int) = (29300749367497636977467970496132388690927153763762526444993481748285424332290592158180469556200865209841974918552888044033875172847121 : Int) * 4746911826712335124864654641046866586746631997782102435953699676911143174735392538070174258016551849173732379803669332461849 * 5436034858359174392714169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P02LogP5 * (q11EdgeS005G001082P02LogY ^ 2)) = N3.frac (29300749367497636977467970496132388690927153763762526444993481748285424332290592158180469556200865209841974918552888044033875172847121) (25804378159565678449969154760607072454007624444183323999612411335891747402678152795633047902412554039050952130612915535027453410940479201265754238481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25804378159565678449969154760607072454007624444183323999612411335891747402678152795633047902412554039050952130612915535027453410940479201265754238481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25804378159565678449969154760607072454007624444183323999612411335891747402678152795633047902412554039050952130612915535027453410940479201265754238481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29300749367497636977467970496132388690927153763762526444993481748285424332290592158180469556200865209841974918552888044033875172847121 : Int) * 25804378159565678449969154760607072454007624444183323999612411335891747402678152795633047902412554039050952130612915535027453410940479201265754238481 = (29300749367497636977467970496132388690927153763762526444993481748285424332290592158180469556200865209841974918552888044033875172847121 : Int) * 25804378159565678449969154760607072454007624444183323999612411335891747402678152795633047902412554039050952130612915535027453410940479201265754238481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P02LogP5 * (q11EdgeS005G001082P02LogY ^ 2)) = q11EdgeS005G001082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P02LogY ^ 2) 5 q11EdgeS005G001082P02LogP5 q11EdgeS005G001082P02LogP6 q11EdgeS005G001082P02LogP5_exact hBridge19
def q11EdgeS005G001082P02LogPositive : QI := ⟨((13863043317 : Rat) / 17179869184), ((443617386145 : Rat) / 549755813888)⟩
theorem q11EdgeS005G001082P02LogPositive_exact : logPos q11EdgeS005G001082P02LogArgument q11EdgeS005G001082P02LogK = q11EdgeS005G001082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082P02LogArgument q11EdgeS005G001082P02LogK q11EdgeS005G001082P02LogDown q11EdgeS005G001082P02LogUp q11EdgeS005G001082P02LogY q11EdgeS005G001082P02LogH0 q11EdgeS005G001082P02LogP6 q11EdgeS005G001082P02LogPositive
    q11EdgeS005G001082P02LogDown_exact q11EdgeS005G001082P02LogUp_exact q11EdgeS005G001082P02LogY_exact q11EdgeS005G001082P02LogH0_exact q11EdgeS005G001082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P02LogDown = N3.frac (1232018954987) (1099511627776) := by simp only [q11EdgeS005G001082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P02LogUp = N3.frac (308004738747) (274877906944) := by simp only [q11EdgeS005G001082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P02LogY = N3.frac (132507327211) (2331530582763) := by simp only [q11EdgeS005G001082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082P02LogH0 = N3.frac (87120596520516188612036036771711258130962020677588699640279840636082824237117019769702075008482889576029308866330417982168188) (87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565) := by simp only [q11EdgeS005G001082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P02LogP6 = N3.frac (29300749367497636977467970496132388690927153763762526444993481748285424332290592158180469556200865209841974918552888044033875172847121) (25804378159565678449969154760607072454007624444183323999612411335891747402678152795633047902412554039050952130612915535027453410940479201265754238481) := by simp only [q11EdgeS005G001082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1232018954987 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2331530582763 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2331530582763 ≤ (132507327211 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G001082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (132507327211 : Int) * (87120596520516188612036036771711258130962020677588699640279840636082824237117019769702075008482889576029308866330417982168188 : Int) * (202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095 : Int) = (11544117389961546679037651057432771789571868764138993757710558838772361164484666389921068717134707849745696692077028156405558450550963668 : Int) * 2331530582763 * 87026716823059477289185335085859220757021586626005211325817827410037624870148863197953194730303450568185093629733937761800565 := by decide +kernel
  have hBridge21 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogH0) = N3.frac (11544117389961546679037651057432771789571868764138993757710558838772361164484666389921068717134707849745696692077028156405558450550963668) (202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (11544117389961546679037651057432771789571868764138993757710558838772361164484666389921068717134707849745696692077028156405558450550963668 : Int) * (202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095 : Int) = (23088234779923093358075302114865543579143737528277987515421117677544722328969332779842137434269415699491393384154056312811116901101927336 : Int) * 1 * 202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogH0)) = N3.frac (23088234779923093358075302114865543579143737528277987515421117677544722328969332779842137434269415699491393384154056312811116901101927336) (202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (25804378159565678449969154760607072454007624444183323999612411335891747402678152795633047902412554039050952130612915535027453410940479201265754238481 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (60163696848208995679430053938372743394351761135191989370422769388099353160048585214530677817413836872315695880537947449757054390413887592033624746880343209903003 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (132507327211 : Int) * (29300749367497636977467970496132388690927153763762526444993481748285424332290592158180469556200865209841974918552888044033875172847121 : Int) * (60163696848208995679430053938372743394351761135191989370422769388099353160048585214530677817413836872315695880537947449757054390413887592033624746880343209903003 : Int) = (3882563983966510671242641400803108438243720310739791286146791878782213060220810688240970149873132000401836748135142610659846473896782644826309531 : Int) * 2331530582763 * 25804378159565678449969154760607072454007624444183323999612411335891747402678152795633047902412554039050952130612915535027453410940479201265754238481 := by decide +kernel
  have hBridge31 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogP6) = N3.frac (3882563983966510671242641400803108438243720310739791286146791878782213060220810688240970149873132000401836748135142610659846473896782644826309531) (60163696848208995679430053938372743394351761135191989370422769388099353160048585214530677817413836872315695880537947449757054390413887592033624746880343209903003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2331530582763 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (132507327211 : Int) * (132507327211 : Int) * (5436034858359174392714169 : Int) = (17558191764603021038521 : Int) * 2331530582763 * 2331530582763 := by decide +kernel
  have hBridge36 : (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) = N3.frac (17558191764603021038521) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G001082P02LogY ^ 2) = (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogY) := pow_two q11EdgeS005G001082P02LogY
  have hBridge38 : (q11EdgeS005G001082P02LogY ^ 2) = N3.frac (17558191764603021038521) (5436034858359174392714169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5436034858359174392714169 - (17558191764603021038521 : Int) * 1) * (5436034858359174392714169 : Int) = (5418476666594571371675648 : Int) * 1 * 5436034858359174392714169 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G001082P02LogY ^ 2)) = N3.frac (5418476666594571371675648) (5436034858359174392714169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (60163696848208995679430053938372743394351761135191989370422769388099353160048585214530677817413836872315695880537947449757054390413887592033624746880343209903003 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5436034858359174392714169 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (59969370330066109478698903316869519673720630211669260732154759827696555268745100001496120708020308416504452951153920983214154654182238094429376564934527969918976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5418476666594571371675648 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3882563983966510671242641400803108438243720310739791286146791878782213060220810688240970149873132000401836748135142610659846473896782644826309531 : Int) * 5436034858359174392714169 * (59969370330066109478698903316869519673720630211669260732154759827696555268745100001496120708020308416504452951153920983214154654182238094429376564934527969918976 : Int) = (3882563983966510671242641400803108438243720310739791286146791878782213060220810688240970149873132000401836748135142610659846473896782644826309531 : Int) * 60163696848208995679430053938372743394351761135191989370422769388099353160048585214530677817413836872315695880537947449757054390413887592033624746880343209903003 * (5418476666594571371675648 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogP6) / ((1 : Rat) - (q11EdgeS005G001082P02LogY ^ 2))) = N3.frac (3882563983966510671242641400803108438243720310739791286146791878782213060220810688240970149873132000401836748135142610659846473896782644826309531) (59969370330066109478698903316869519673720630211669260732154759827696555268745100001496120708020308416504452951153920983214154654182238094429376564934527969918976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (59969370330066109478698903316869519673720630211669260732154759827696555268745100001496120708020308416504452951153920983214154654182238094429376564934527969918976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (29984685165033054739349451658434759836860315105834630366077379913848277634372550000748060354010154208252226475576960491607077327091119047214688282467263984959488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (3882563983966510671242641400803108438243720310739791286146791878782213060220810688240970149873132000401836748135142610659846473896782644826309531 : Int) * (29984685165033054739349451658434759836860315105834630366077379913848277634372550000748060354010154208252226475576960491607077327091119047214688282467263984959488 : Int) = (3882563983966510671242641400803108438243720310739791286146791878782213060220810688240970149873132000401836748135142610659846473896782644826309531 : Int) * 1 * 59969370330066109478698903316869519673720630211669260732154759827696555268745100001496120708020308416504452951153920983214154654182238094429376564934527969918976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogP6) / ((1 : Rat) - (q11EdgeS005G001082P02LogY ^ 2)))) = N3.frac (3882563983966510671242641400803108438243720310739791286146791878782213060220810688240970149873132000401836748135142610659846473896782644826309531) (29984685165033054739349451658434759836860315105834630366077379913848277634372550000748060354010154208252226475576960491607077327091119047214688282467263984959488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G001082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G001082P02LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G001082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((308004738747 : Int) * 1099511627776 - (1232018954987 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G001082P02LogUp - q11EdgeS005G001082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1232018954987 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1232018954987 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1232018954987 : Int) = (1 : Int) * 1099511627776 * (1232018954987 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G001082P02LogUp - q11EdgeS005G001082P02LogDown) / q11EdgeS005G001082P02LogDown) = N3.frac (1) (1232018954987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (29984685165033054739349451658434759836860315105834630366077379913848277634372550000748060354010154208252226475576960491607077327091119047214688282467263984959488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((23088234779923093358075302114865543579143737528277987515421117677544722328969332779842137434269415699491393384154056312811116901101927336 : Int) * 29984685165033054739349451658434759836860315105834630366077379913848277634372550000748060354010154208252226475576960491607077327091119047214688282467263984959488 - (3882563983966510671242641400803108438243720310739791286146791878782213060220810688240970149873132000401836748135142610659846473896782644826309531 : Int) * 202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095) * (1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840 : Int) = (187654592141805581545889207429948137792525156089264703090626424680109722025964948402348011772127232192212185681045446237774555099689293864410723129309953538046387 : Int) * 202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095 * 29984685165033054739349451658434759836860315105834630366077379913848277634372550000748060354010154208252226475576960491607077327091119047214688282467263984959488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogP6) / ((1 : Rat) - (q11EdgeS005G001082P02LogY ^ 2))))) = N3.frac (187654592141805581545889207429948137792525156089264703090626424680109722025964948402348011772127232192212185681045446237774555099689293864410723129309953538046387) (1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G001082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (157275932700807381693288787957564524748546345789041964543748464132466818799065613750566799113326881547343488326714785293425488757134585151367936662263824384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((187654592141805581545889207429948137792525156089264703090626424680109722025964948402348011772127232192212185681045446237774555099689293864410723129309953538046387 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840) * (157275932700807381693288787957564524748546345789041964543748464132466818799065613750566799113326881547343488326714785293425488757134585151367936662263824384000000000000000000000 : Int) = (126911505809633350248224269127425561637048140871490259871385015107086913174251659232166346969994891132205059839748450449790701583465040230880105364344125939316046164717393096003 : Int) * 1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogP6) / ((1 : Rat) - (q11EdgeS005G001082P02LogY ^ 2))))) + ((q11EdgeS005G001082P02LogK : Rat) * L2.lo)) = N3.frac (126911505809633350248224269127425561637048140871490259871385015107086913174251659232166346969994891132205059839748450449790701583465040230880105364344125939316046164717393096003) (157275932700807381693288787957564524748546345789041964543748464132466818799065613750566799113326881547343488326714785293425488757134585151367936662263824384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (29984685165033054739349451658434759836860315105834630366077379913848277634372550000748060354010154208252226475576960491607077327091119047214688282467263984959488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((23088234779923093358075302114865543579143737528277987515421117677544722328969332779842137434269415699491393384154056312811116901101927336 : Int) * 29984685165033054739349451658434759836860315105834630366077379913848277634372550000748060354010154208252226475576960491607077327091119047214688282467263984959488 + (3882563983966510671242641400803108438243720310739791286146791878782213060220810688240970149873132000401836748135142610659846473896782644826309531 : Int) * 202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095) * (1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840 : Int) = (187654592141806008627927443746121974483079244431192909899860606057151198173071614445784636061302938698928671725565490439816849965376466447522851775400884432094797 : Int) * 202905451790418439040664447790246779612195605890300817293159007008899578469254561214485775938342024719070354817783286854409643194632661095 * 29984685165033054739349451658434759836860315105834630366077379913848277634372550000748060354010154208252226475576960491607077327091119047214688282467263984959488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogP6) / ((1 : Rat) - (q11EdgeS005G001082P02LogY ^ 2))))) = N3.frac (187654592141806008627927443746121974483079244431192909899860606057151198173071614445784636061302938698928671725565490439816849965376466447522851775400884432094797) (1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1232018954987 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((187654592141806008627927443746121974483079244431192909899860606057151198173071614445784636061302938698928671725565490439816849965376466447522851775400884432094797 : Int) * 1232018954987 + (1 : Int) * 1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840) * (1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840 : Int) = (187654592143144590049423689775180570452158042848401792623783161409025024752984920256432138011124450044765260846022446489427850678984263384597503283322512411543117 : Int) * 1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840 * 1232018954987 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogP6) / ((1 : Rat) - (q11EdgeS005G001082P02LogY ^ 2))))) + ((q11EdgeS005G001082P02LogUp - q11EdgeS005G001082P02LogDown) / q11EdgeS005G001082P02LogDown)) = N3.frac (187654592143144590049423689775180570452158042848401792623783161409025024752984920256432138011124450044765260846022446489427850678984263384597503283322512411543117) (1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G001082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (157275932700807381693288787957564524748546345789041964543748464132466818799065613750566799113326881547343488326714785293425488757134585151367936662263824384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((187654592143144590049423689775180570452158042848401792623783161409025024752984920256432138011124450044765260846022446489427850678984263384597503283322512411543117 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840) * (157275932700807381693288787957564524748546345789041964543748464132466818799065613750566799113326881547343488326714785293425488757134585151367936662263824384000000000000000000000 : Int) = (126911505809761048050308585383882818971785642645357962481799906737234485443419962507212293235109456800558542895287348796987964160088165531022886565420878642133346756714129576637 : Int) * 1649157684076818010664219841213911791027317330820904670134255895261655269890490250041143319470558481453872456156732827038389252990011547596807855535699519172771840 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogP6) / ((1 : Rat) - (q11EdgeS005G001082P02LogY ^ 2))))) + ((q11EdgeS005G001082P02LogUp - q11EdgeS005G001082P02LogDown) / q11EdgeS005G001082P02LogDown)) + ((q11EdgeS005G001082P02LogK : Rat) * L2.hi)) = N3.frac (126911505809761048050308585383882818971785642645357962481799906737234485443419962507212293235109456800558542895287348796987964160088165531022886565420878642133346756714129576637) (157275932700807381693288787957564524748546345789041964543748464132466818799065613750566799113326881547343488326714785293425488757134585151367936662263824384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (157275932700807381693288787957564524748546345789041964543748464132466818799065613750566799113326881547343488326714785293425488757134585151367936662263824384000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (887234772288 : Int) * 157275932700807381693288787957564524748546345789041964543748464132466818799065613750566799113326881547343488326714785293425488757134585151367936662263824384000000000000000000000 ≤ (126911505809633350248224269127425561637048140871490259871385015107086913174251659232166346969994891132205059839748450449790701583465040230880105364344125939316046164717393096003 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (126911505809633350248224269127425561637048140871490259871385015107086913174251659232166346969994891132205059839748450449790701583465040230880105364344125939316046164717393096003 : Int) * 1099511627776 < ((887234772288 : Int)+1) * 157275932700807381693288787957564524748546345789041964543748464132466818799065613750566799113326881547343488326714785293425488757134585151367936662263824384000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogP6) / ((1 : Rat) - (q11EdgeS005G001082P02LogY ^ 2))))) + ((q11EdgeS005G001082P02LogK : Rat) * L2.lo))) = N3.frac (887234772288) 1099511627776 := root129_rdn_cert (887234772288 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (157275932700807381693288787957564524748546345789041964543748464132466818799065613750566799113326881547343488326714785293425488757134585151367936662263824384000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((887234772290 : Int)-1) * 157275932700807381693288787957564524748546345789041964543748464132466818799065613750566799113326881547343488326714785293425488757134585151367936662263824384000000000000000000000 < (126911505809761048050308585383882818971785642645357962481799906737234485443419962507212293235109456800558542895287348796987964160088165531022886565420878642133346756714129576637 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (126911505809761048050308585383882818971785642645357962481799906737234485443419962507212293235109456800558542895287348796987964160088165531022886565420878642133346756714129576637 : Int) * 1099511627776 ≤ (887234772290 : Int) * 157275932700807381693288787957564524748546345789041964543748464132466818799065613750566799113326881547343488326714785293425488757134585151367936662263824384000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogP6) / ((1 : Rat) - (q11EdgeS005G001082P02LogY ^ 2))))) + ((q11EdgeS005G001082P02LogUp - q11EdgeS005G001082P02LogDown) / q11EdgeS005G001082P02LogDown)) + ((q11EdgeS005G001082P02LogK : Rat) * L2.hi))) = N3.frac (887234772290) 1099511627776 := root129_rup_cert (887234772290 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G001082P02LogPositive.lo = N3.frac (13863043317) (17179869184) := by simp only [q11EdgeS005G001082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G001082P02LogPositive.hi = N3.frac (443617386145) (549755813888) := by simp only [q11EdgeS005G001082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (887234772288 : Int) * 17179869184 = (13863043317 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogP6) / ((1 : Rat) - (q11EdgeS005G001082P02LogY ^ 2))))) + ((q11EdgeS005G001082P02LogK : Rat) * L2.lo))) = q11EdgeS005G001082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (887234772290 : Int) * 549755813888 = (443617386145 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G001082P02LogY * q11EdgeS005G001082P02LogP6) / ((1 : Rat) - (q11EdgeS005G001082P02LogY ^ 2))))) + ((q11EdgeS005G001082P02LogUp - q11EdgeS005G001082P02LogDown) / q11EdgeS005G001082P02LogDown)) + ((q11EdgeS005G001082P02LogK : Rat) * L2.hi))) = q11EdgeS005G001082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G001082P02LogValue : QI := ⟨((13863043317 : Rat) / 17179869184), ((443617386145 : Rat) / 549755813888)⟩
theorem q11EdgeS005G001082P02LogValue_exact : logI q11EdgeS005G001082P02LogArgument = q11EdgeS005G001082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082P02LogArgument q11EdgeS005G001082P02LogK q11EdgeS005G001082P02LogPositive q11EdgeS005G001082P02LogValue q11EdgeS005G001082P02LogK_exact q11EdgeS005G001082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P02LogArgument = N3.frac (129857558076530555592944761110889480128533081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57945494459214397845373122565911102025000000 < (129857558076530555592944761110889480128533081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P02LogPositive.lo = N3.frac (13863043317) (17179869184) := by simp only [q11EdgeS005G001082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082P02LogPositive.hi = N3.frac (443617386145) (549755813888) := by simp only [q11EdgeS005G001082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082P02LogValue.lo = N3.frac (13863043317) (17179869184) := by simp only [q11EdgeS005G001082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082P02LogValue.hi = N3.frac (443617386145) (549755813888) := by simp only [q11EdgeS005G001082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (13863043317 : Int) * 17179869184 = (13863043317 : Int) * 17179869184 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P02LogPositive.lo = q11EdgeS005G001082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (443617386145 : Int) * 549755813888 = (443617386145 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082P02LogPositive.hi = q11EdgeS005G001082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082P02AtanMagnitude : Rat := ((7833551590793449112741 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082P02AtanReduced : Rat := ((7833551590793449112741 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082P02AtanRatio : Rat := ((6506052022623796450964 : Rat) / 56604860559780347338223)
def q11EdgeS005G001082P02AtanDown : Rat := ((126375717191 : Rat) / 1099511627776)
def q11EdgeS005G001082P02AtanUp : Rat := ((15796964649 : Rat) / 137438953472)
def q11EdgeS005G001082P02AtanIndex : Nat := 3
theorem q11EdgeS005G001082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082P02AtanArgument = q11EdgeS005G001082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082P02AtanArgument = N3.frac (7833551590793449112741) (8276051446850000000000) := by simp only [q11EdgeS005G001082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8276051446850000000000 ≤ (7833551590793449112741 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P02AtanMagnitude = N3.frac (7833551590793449112741) (8276051446850000000000) := by simp only [q11EdgeS005G001082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7833551590793449112741 : Int) * 8276051446850000000000 = (7833551590793449112741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P02AtanArgument = q11EdgeS005G001082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082P02AtanMagnitude = q11EdgeS005G001082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G001082P02AtanMagnitude = N3.frac (7833551590793449112741) (8276051446850000000000) := by simp only [q11EdgeS005G001082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (7833551590793449112741 : Int) * 1 ≤ (1 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G001082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P02AtanReduced = N3.frac (7833551590793449112741) (8276051446850000000000) := by simp only [q11EdgeS005G001082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7833551590793449112741 : Int) * 8276051446850000000000 = (7833551590793449112741 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P02AtanMagnitude = q11EdgeS005G001082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P02AtanIndex_exact : atIdx q11EdgeS005G001082P02AtanReduced = q11EdgeS005G001082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G001082P02AtanReduced = N3.frac (7833551590793449112741) (8276051446850000000000) := by simp only [q11EdgeS005G001082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 8276051446850000000000 ≤ (7833551590793449112741 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 8276051446850000000000 ≤ (7833551590793449112741 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 8276051446850000000000 ≤ (7833551590793449112741 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G001082P02AtanIndex]
theorem q11EdgeS005G001082P02AtanRatio_exact : (q11EdgeS005G001082P02AtanReduced - (q11EdgeS005G001082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082P02AtanReduced * ((q11EdgeS005G001082P02AtanIndex : Rat) / 4)) = q11EdgeS005G001082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G001082P02AtanReduced = N3.frac (7833551590793449112741) (8276051446850000000000) := by simp only [q11EdgeS005G001082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G001082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G001082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G001082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7833551590793449112741 : Int) * 4 - (3 : Int) * 8276051446850000000000) * (8276051446850000000000 : Int) = (1626513005655949112741 : Int) * 8276051446850000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082P02AtanReduced - ((q11EdgeS005G001082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1626513005655949112741) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33104205787400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7833551590793449112741 : Int) * (3 : Int) * (33104205787400000000000 : Int) = (23500654772380347338223 : Int) * 8276051446850000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P02AtanReduced * ((q11EdgeS005G001082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (23500654772380347338223) (33104205787400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (33104205787400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33104205787400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 33104205787400000000000 + (23500654772380347338223 : Int) * 1) * (33104205787400000000000 : Int) = (56604860559780347338223 : Int) * 1 * 33104205787400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082P02AtanReduced * ((q11EdgeS005G001082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (56604860559780347338223) (33104205787400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (33104205787400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56604860559780347338223 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56604860559780347338223 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1626513005655949112741 : Int) * 33104205787400000000000 * (56604860559780347338223 : Int) = (6506052022623796450964 : Int) * 8276051446850000000000 * (56604860559780347338223 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082P02AtanReduced - ((q11EdgeS005G001082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P02AtanReduced * ((q11EdgeS005G001082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6506052022623796450964) (56604860559780347338223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082P02AtanRatio = N3.frac (6506052022623796450964) (56604860559780347338223) := by simp only [q11EdgeS005G001082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (56604860559780347338223 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (56604860559780347338223 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (6506052022623796450964 : Int) * 56604860559780347338223 = (6506052022623796450964 : Int) * 56604860559780347338223 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082P02AtanReduced - ((q11EdgeS005G001082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P02AtanReduced * ((q11EdgeS005G001082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082P02AtanDown_exact : rdn q11EdgeS005G001082P02AtanRatio = q11EdgeS005G001082P02AtanDown := by
  have hBridge1 : q11EdgeS005G001082P02AtanRatio = N3.frac (6506052022623796450964) (56604860559780347338223) := by simp only [q11EdgeS005G001082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (56604860559780347338223 : Nat) := by decide +kernel
  have hInt3 : (126375717191 : Int) * 56604860559780347338223 ≤ (6506052022623796450964 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (6506052022623796450964 : Int) * 1099511627776 < ((126375717191 : Int)+1) * 56604860559780347338223 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082P02AtanRatio) = N3.frac (126375717191) 1099511627776 := root129_rdn_cert (126375717191 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (126375717191 : Int) * 1099511627776 = (126375717191 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082P02AtanRatio) = q11EdgeS005G001082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082P02AtanUp_exact : rup q11EdgeS005G001082P02AtanRatio = q11EdgeS005G001082P02AtanUp := by
  have hBridge1 : q11EdgeS005G001082P02AtanRatio = N3.frac (6506052022623796450964) (56604860559780347338223) := by simp only [q11EdgeS005G001082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (56604860559780347338223 : Nat) := by decide +kernel
  have hInt3 : ((126375717192 : Int)-1) * 56604860559780347338223 < (6506052022623796450964 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (6506052022623796450964 : Int) * 1099511627776 ≤ (126375717192 : Int) * 56604860559780347338223 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082P02AtanRatio) = N3.frac (126375717192) 1099511627776 := root129_rup_cert (126375717192 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P02AtanUp = N3.frac (15796964649) (137438953472) := by simp only [q11EdgeS005G001082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (126375717192 : Int) * 137438953472 = (15796964649 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082P02AtanRatio) = q11EdgeS005G001082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082P02AtanH0 : Rat := ((8908404164941823148603652758652763818945308856096034119029606000059364521327792497611131327228467854980513148522604016742133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G001082P02AtanH1 : Rat := ((2447692603737117060579925621195605421116452885533711833325898827192519615641707415135589324885025147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G001082P02AtanH2 : Rat := ((1212988465981483561310263319283275485296533472301227870444237887370116553493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G001082P02AtanH3 : Rat := ((143218050827187783004685128674661083542548591909855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G001082P02AtanH4 : Rat := ((13154446618701064405393607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G001082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P02AtanP1 : Rat := ((15970821895539612930481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G001082P02AtanP2 : Rat := ((255067152019047515035193317477732292538891361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G001082P02AtanP3 : Rat := ((4073632056298735043539848075849574646521178605124466633972104474641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G001082P02AtanP4 : Rat := ((65059252039107894825770686345969914039004042986674043817179850326933748349462722960432321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G001082P02AtanP5 : Rat := ((1039049726973614576598500673687270705123849172863941646794251407169943434801961053212783107711017023545478476401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G001082P02AtanP6 : Rat := ((16594478130104660435318204296540248353663299929591702582835746429287519635534295689224469516327033085159654343320585417123054612078881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G001082P02AtanH6_exact : hsum (-q11EdgeS005G001082P02AtanDown ^ 2) 6 0 = q11EdgeS005G001082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge8 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (-15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082P02AtanH5_exact : hsum (-q11EdgeS005G001082P02AtanDown ^ 2) 5 1 = q11EdgeS005G001082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge8 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (-15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-15970821895539612930481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH6)) = q11EdgeS005G001082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P02AtanDown ^ 2) 5 0 q11EdgeS005G001082P02AtanH6 q11EdgeS005G001082P02AtanH5 q11EdgeS005G001082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4f77480909e67296 : q11EdgeS005G001082P02AtanH4 = N3.frac (13154446618701064405393607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanH4_exact : hsum (-q11EdgeS005G001082P02AtanDown ^ 2) 4 2 = q11EdgeS005G001082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge8 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (-15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P02AtanH4 = N3.frac (13154446618701064405393607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f77480909e67296
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15970821895539612930481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15970821895539612930481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH5) = N3.frac (-15970821895539612930481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15970821895539612930481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13154446618701064405393607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH5)) = N3.frac (13154446618701064405393607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13154446618701064405393607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13154446618701064405393607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH5)) = q11EdgeS005G001082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P02AtanDown ^ 2) 4 1 q11EdgeS005G001082P02AtanH5 q11EdgeS005G001082P02AtanH4 q11EdgeS005G001082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd5f20fa9b466439 : q11EdgeS005G001082P02AtanH3 = N3.frac (143218050827187783004685128674661083542548591909855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanH3_exact : hsum (-q11EdgeS005G001082P02AtanDown ^ 2) 3 3 = q11EdgeS005G001082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge8 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (-15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P02AtanH3 = N3.frac (143218050827187783004685128674661083542548591909855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd5f20fa9b466439
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P02AtanH4 = N3.frac (13154446618701064405393607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f77480909e67296
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15970821895539612930481 : Int) * (13154446618701064405393607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-210087324081657985354238537750133629055532834967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH4) = N3.frac (-210087324081657985354238537750133629055532834967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-210087324081657985354238537750133629055532834967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143218050827187783004685128674661083542548591909855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH4)) = N3.frac (143218050827187783004685128674661083542548591909855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143218050827187783004685128674661083542548591909855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143218050827187783004685128674661083542548591909855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH4)) = q11EdgeS005G001082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P02AtanDown ^ 2) 3 2 q11EdgeS005G001082P02AtanH4 q11EdgeS005G001082P02AtanH3 q11EdgeS005G001082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5b22bf4b549c2efa : q11EdgeS005G001082P02AtanH2 = N3.frac (1212988465981483561310263319283275485296533472301227870444237887370116553493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanH2_exact : hsum (-q11EdgeS005G001082P02AtanDown ^ 2) 2 4 = q11EdgeS005G001082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge8 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (-15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P02AtanH2 = N3.frac (1212988465981483561310263319283275485296533472301227870444237887370116553493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b22bf4b549c2efa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P02AtanH3 = N3.frac (143218050827187783004685128674661083542548591909855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd5f20fa9b466439
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15970821895539612930481 : Int) * (143218050827187783004685128674661083542548591909855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2287309981987355818192369746313409234382573646715213506807042025133790255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH3) = N3.frac (-2287309981987355818192369746313409234382573646715213506807042025133790255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2287309981987355818192369746313409234382573646715213506807042025133790255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212988465981483561310263319283275485296533472301227870444237887370116553493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH3)) = N3.frac (1212988465981483561310263319283275485296533472301227870444237887370116553493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212988465981483561310263319283275485296533472301227870444237887370116553493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212988465981483561310263319283275485296533472301227870444237887370116553493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH3)) = q11EdgeS005G001082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P02AtanDown ^ 2) 2 3 q11EdgeS005G001082P02AtanH3 q11EdgeS005G001082P02AtanH2 q11EdgeS005G001082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_857931da2322ab42 : q11EdgeS005G001082P02AtanH1 = N3.frac (2447692603737117060579925621195605421116452885533711833325898827192519615641707415135589324885025147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanH1_exact : hsum (-q11EdgeS005G001082P02AtanDown ^ 2) 1 5 = q11EdgeS005G001082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge8 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (-15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P02AtanH1 = N3.frac (2447692603737117060579925621195605421116452885533711833325898827192519615641707415135589324885025147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_857931da2322ab42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P02AtanH2 = N3.frac (1212988465981483561310263319283275485296533472301227870444237887370116553493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b22bf4b549c2efa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15970821895539612930481 : Int) * (1212988465981483561310263319283275485296533472301227870444237887370116553493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19372422751534084586324449430227271249670837788222115962934229842144167634932420140931885526720133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH2) = N3.frac (-19372422751534084586324449430227271249670837788222115962934229842144167634932420140931885526720133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19372422751534084586324449430227271249670837788222115962934229842144167634932420140931885526720133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447692603737117060579925621195605421116452885533711833325898827192519615641707415135589324885025147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH2)) = N3.frac (2447692603737117060579925621195605421116452885533711833325898827192519615641707415135589324885025147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447692603737117060579925621195605421116452885533711833325898827192519615641707415135589324885025147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447692603737117060579925621195605421116452885533711833325898827192519615641707415135589324885025147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH2)) = q11EdgeS005G001082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P02AtanDown ^ 2) 1 4 q11EdgeS005G001082P02AtanH2 q11EdgeS005G001082P02AtanH1 q11EdgeS005G001082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e93b29a70548f7a7 : q11EdgeS005G001082P02AtanH0 = N3.frac (8908404164941823148603652758652763818945308856096034119029606000059364521327792497611131327228467854980513148522604016742133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanH0_exact : hsum (-q11EdgeS005G001082P02AtanDown ^ 2) 0 6 = q11EdgeS005G001082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge8 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (-15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P02AtanH0 = N3.frac (8908404164941823148603652758652763818945308856096034119029606000059364521327792497611131327228467854980513148522604016742133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e93b29a70548f7a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P02AtanH1 = N3.frac (2447692603737117060579925621195605421116452885533711833325898827192519615641707415135589324885025147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_857931da2322ab42
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15970821895539612930481 : Int) * (2447692603737117060579925621195605421116452885533711833325898827192519615641707415135589324885025147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-39091662629315114554107172337672325607121716057225352928628670353979488960562241780589821887209730944891342362966047805707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH1) = N3.frac (-39091662629315114554107172337672325607121716057225352928628670353979488960562241780589821887209730944891342362966047805707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-39091662629315114554107172337672325607121716057225352928628670353979488960562241780589821887209730944891342362966047805707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8908404164941823148603652758652763818945308856096034119029606000059364521327792497611131327228467854980513148522604016742133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH1)) = N3.frac (8908404164941823148603652758652763818945308856096034119029606000059364521327792497611131327228467854980513148522604016742133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8908404164941823148603652758652763818945308856096034119029606000059364521327792497611131327228467854980513148522604016742133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8908404164941823148603652758652763818945308856096034119029606000059364521327792497611131327228467854980513148522604016742133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P02AtanDown ^ 2)) * q11EdgeS005G001082P02AtanH1)) = q11EdgeS005G001082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P02AtanDown ^ 2) 0 5 q11EdgeS005G001082P02AtanH1 q11EdgeS005G001082P02AtanH0 q11EdgeS005G001082P02AtanH1_exact hBridge33
theorem q11EdgeS005G001082P02AtanP0_exact : (q11EdgeS005G001082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G001082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ef796520176e9432 : q11EdgeS005G001082P02AtanP1 = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanP1_exact : (q11EdgeS005G001082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G001082P02AtanP1 = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef796520176e9432
  have hBridge2 : q11EdgeS005G001082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge10 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15970821895539612930481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P02AtanP0 * (q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15970821895539612930481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15970821895539612930481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P02AtanP0 * (q11EdgeS005G001082P02AtanDown ^ 2)) = q11EdgeS005G001082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P02AtanDown ^ 2) 0 q11EdgeS005G001082P02AtanP0 q11EdgeS005G001082P02AtanP1 q11EdgeS005G001082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_495fe83727e6613f : q11EdgeS005G001082P02AtanP2 = N3.frac (255067152019047515035193317477732292538891361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanP2_exact : (q11EdgeS005G001082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G001082P02AtanP2 = N3.frac (255067152019047515035193317477732292538891361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_495fe83727e6613f
  have hBridge2 : q11EdgeS005G001082P02AtanP1 = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef796520176e9432
  have hBridge3 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge10 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15970821895539612930481 : Int) * (15970821895539612930481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (255067152019047515035193317477732292538891361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P02AtanP1 * (q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (255067152019047515035193317477732292538891361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255067152019047515035193317477732292538891361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (255067152019047515035193317477732292538891361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P02AtanP1 * (q11EdgeS005G001082P02AtanDown ^ 2)) = q11EdgeS005G001082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P02AtanDown ^ 2) 1 q11EdgeS005G001082P02AtanP1 q11EdgeS005G001082P02AtanP2 q11EdgeS005G001082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f0fc252ea35492b : q11EdgeS005G001082P02AtanP3 = N3.frac (4073632056298735043539848075849574646521178605124466633972104474641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanP3_exact : (q11EdgeS005G001082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G001082P02AtanP3 = N3.frac (4073632056298735043539848075849574646521178605124466633972104474641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f0fc252ea35492b
  have hBridge2 : q11EdgeS005G001082P02AtanP2 = N3.frac (255067152019047515035193317477732292538891361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_495fe83727e6613f
  have hBridge3 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge10 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255067152019047515035193317477732292538891361 : Int) * (15970821895539612930481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4073632056298735043539848075849574646521178605124466633972104474641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P02AtanP2 * (q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (4073632056298735043539848075849574646521178605124466633972104474641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4073632056298735043539848075849574646521178605124466633972104474641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4073632056298735043539848075849574646521178605124466633972104474641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P02AtanP2 * (q11EdgeS005G001082P02AtanDown ^ 2)) = q11EdgeS005G001082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P02AtanDown ^ 2) 2 q11EdgeS005G001082P02AtanP2 q11EdgeS005G001082P02AtanP3 q11EdgeS005G001082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5df95c3781fbaec8 : q11EdgeS005G001082P02AtanP4 = N3.frac (65059252039107894825770686345969914039004042986674043817179850326933748349462722960432321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanP4_exact : (q11EdgeS005G001082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G001082P02AtanP4 = N3.frac (65059252039107894825770686345969914039004042986674043817179850326933748349462722960432321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5df95c3781fbaec8
  have hBridge2 : q11EdgeS005G001082P02AtanP3 = N3.frac (4073632056298735043539848075849574646521178605124466633972104474641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f0fc252ea35492b
  have hBridge3 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge10 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4073632056298735043539848075849574646521178605124466633972104474641 : Int) * (15970821895539612930481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (65059252039107894825770686345969914039004042986674043817179850326933748349462722960432321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P02AtanP3 * (q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (65059252039107894825770686345969914039004042986674043817179850326933748349462722960432321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65059252039107894825770686345969914039004042986674043817179850326933748349462722960432321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (65059252039107894825770686345969914039004042986674043817179850326933748349462722960432321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P02AtanP3 * (q11EdgeS005G001082P02AtanDown ^ 2)) = q11EdgeS005G001082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P02AtanDown ^ 2) 3 q11EdgeS005G001082P02AtanP3 q11EdgeS005G001082P02AtanP4 q11EdgeS005G001082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8bb010d91bef4726 : q11EdgeS005G001082P02AtanP5 = N3.frac (1039049726973614576598500673687270705123849172863941646794251407169943434801961053212783107711017023545478476401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanP5_exact : (q11EdgeS005G001082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G001082P02AtanP5 = N3.frac (1039049726973614576598500673687270705123849172863941646794251407169943434801961053212783107711017023545478476401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bb010d91bef4726
  have hBridge2 : q11EdgeS005G001082P02AtanP4 = N3.frac (65059252039107894825770686345969914039004042986674043817179850326933748349462722960432321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5df95c3781fbaec8
  have hBridge3 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge10 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65059252039107894825770686345969914039004042986674043817179850326933748349462722960432321 : Int) * (15970821895539612930481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1039049726973614576598500673687270705123849172863941646794251407169943434801961053212783107711017023545478476401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P02AtanP4 * (q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (1039049726973614576598500673687270705123849172863941646794251407169943434801961053212783107711017023545478476401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1039049726973614576598500673687270705123849172863941646794251407169943434801961053212783107711017023545478476401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1039049726973614576598500673687270705123849172863941646794251407169943434801961053212783107711017023545478476401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P02AtanP4 * (q11EdgeS005G001082P02AtanDown ^ 2)) = q11EdgeS005G001082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P02AtanDown ^ 2) 4 q11EdgeS005G001082P02AtanP4 q11EdgeS005G001082P02AtanP5 q11EdgeS005G001082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c82a408b524224d7 : q11EdgeS005G001082P02AtanP6 = N3.frac (16594478130104660435318204296540248353663299929591702582835746429287519635534295689224469516327033085159654343320585417123054612078881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanP6_exact : (q11EdgeS005G001082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G001082P02AtanP6 = N3.frac (16594478130104660435318204296540248353663299929591702582835746429287519635534295689224469516327033085159654343320585417123054612078881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c82a408b524224d7
  have hBridge2 : q11EdgeS005G001082P02AtanP5 = N3.frac (1039049726973614576598500673687270705123849172863941646794251407169943434801961053212783107711017023545478476401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bb010d91bef4726
  have hBridge3 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126375717191 : Int) * (126375717191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15970821895539612930481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P02AtanDown ^ 2) = (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanDown) := pow_two q11EdgeS005G001082P02AtanDown
  have hBridge10 : (q11EdgeS005G001082P02AtanDown ^ 2) = N3.frac (15970821895539612930481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1039049726973614576598500673687270705123849172863941646794251407169943434801961053212783107711017023545478476401 : Int) * (15970821895539612930481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16594478130104660435318204296540248353663299929591702582835746429287519635534295689224469516327033085159654343320585417123054612078881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P02AtanP5 * (q11EdgeS005G001082P02AtanDown ^ 2)) = N3.frac (16594478130104660435318204296540248353663299929591702582835746429287519635534295689224469516327033085159654343320585417123054612078881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16594478130104660435318204296540248353663299929591702582835746429287519635534295689224469516327033085159654343320585417123054612078881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16594478130104660435318204296540248353663299929591702582835746429287519635534295689224469516327033085159654343320585417123054612078881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P02AtanP5 * (q11EdgeS005G001082P02AtanDown ^ 2)) = q11EdgeS005G001082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P02AtanDown ^ 2) 5 q11EdgeS005G001082P02AtanP5 q11EdgeS005G001082P02AtanP6 q11EdgeS005G001082P02AtanP5_exact hBridge19
def q11EdgeS005G001082P02AtanSeries : QI := ⟨((17693206692376806979178547293007219603706074649187937532884057443479563754860010453368410862509860324737550944394943134288349291048337898996696024532183462326049 : Rat) / (45045 * 2 ^ 520)), ((17693206692531959316417990386687709333038623398903424930047714655108735317479297805034874165783364930911032495869188518706590396435747063356389318467234724171999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G001082P02AtanShifted : QI := ⟨((11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G001082P02AtanPositive : QI := ⟨((11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G001082P02AtanValue : QI := ⟨((833360532533 : Rat) / 1099511627776), ((833360532535 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_78c560761d5a61a1 : q11EdgeS005G001082P02AtanSeries.lo = N3.frac (17693206692376806979178547293007219603706074649187937532884057443479563754860010453368410862509860324737550944394943134288349291048337898996696024532183462326049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf9269e1c8612d5b : q11EdgeS005G001082P02AtanSeries.hi = N3.frac (17693206692531959316417990386687709333038623398903424930047714655108735317479297805034874165783364930911032495869188518706590396435747063356389318467234724171999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanSeries_exact : atser q11EdgeS005G001082P02AtanRatio = q11EdgeS005G001082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082P02AtanRatio q11EdgeS005G001082P02AtanDown q11EdgeS005G001082P02AtanUp q11EdgeS005G001082P02AtanH0 q11EdgeS005G001082P02AtanP6 q11EdgeS005G001082P02AtanSeries
    q11EdgeS005G001082P02AtanDown_exact q11EdgeS005G001082P02AtanUp_exact q11EdgeS005G001082P02AtanH0_exact q11EdgeS005G001082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P02AtanDown = N3.frac (126375717191) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P02AtanUp = N3.frac (15796964649) (137438953472) := by simp only [q11EdgeS005G001082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P02AtanH0 = N3.frac (8908404164941823148603652758652763818945308856096034119029606000059364521327792497611131327228467854980513148522604016742133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e93b29a70548f7a7
  have hBridge7 : q11EdgeS005G001082P02AtanP6 = N3.frac (16594478130104660435318204296540248353663299929591702582835746429287519635534295689224469516327033085159654343320585417123054612078881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c82a408b524224d7
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (126375717191 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G001082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (126375717191 : Int) * (8908404164941823148603652758652763818945308856096034119029606000059364521327792497611131327228467854980513148522604016742133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1125805965371814359195872387577068658553549479894140124163172319219658979958500192486435875703385331485251730473749584690684429182108403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanH0) = N3.frac (1125805965371814359195872387577068658553549479894140124163172319219658979958500192486435875703385331485251730473749584690684429182108403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (126375717191 : Int) * (16594478130104660435318204296540248353663299929591702582835746429287519635534295689224469516327033085159654343320585417123054612078881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2097139075102341070404860334273531525691456540737891217708634541553027661086141546202801985712345690238236696374797122522901918502128877839743271 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanP6) = N3.frac (2097139075102341070404860334273531525691456540737891217708634541553027661086141546202801985712345690238236696374797122522901918502128877839743271) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2097139075102341070404860334273531525691456540737891217708634541553027661086141546202801985712345690238236696374797122522901918502128877839743271 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2097139075102341070404860334273531525691456540737891217708634541553027661086141546202801985712345690238236696374797122522901918502128877839743271 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanP6) / (13 : Rat)) = N3.frac (2097139075102341070404860334273531525691456540737891217708634541553027661086141546202801985712345690238236696374797122522901918502128877839743271) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1125805965371814359195872387577068658553549479894140124163172319219658979958500192486435875703385331485251730473749584690684429182108403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2097139075102341070404860334273531525691456540737891217708634541553027661086141546202801985712345690238236696374797122522901918502128877839743271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17693206692376806979178547293007219603706074649187937532884057443479563754860010453368410862509860324737550944394943134288349291048337898996696024532183462326049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanH0) - ((q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanP6) / (13 : Rat))) = N3.frac (17693206692376806979178547293007219603706074649187937532884057443479563754860010453368410862509860324737550944394943134288349291048337898996696024532183462326049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1125805965371814359195872387577068658553549479894140124163172319219658979958500192486435875703385331485251730473749584690684429182108403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2097139075102341070404860334273531525691456540737891217708634541553027661086141546202801985712345690238236696374797122522901918502128877839743271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17693206692391340152969006516625125285822590222660979326711371029618284592232972935059737823425045742498537500028294114594226635107421609291915777655612883194079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanH0) + ((q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanP6) / (13 : Rat))) = N3.frac (17693206692391340152969006516625125285822590222660979326711371029618284592232972935059737823425045742498537500028294114594226635107421609291915777655612883194079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((15796964649 : Int) * 1099511627776 - (126375717191 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G001082P02AtanUp - q11EdgeS005G001082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17693206692391340152969006516625125285822590222660979326711371029618284592232972935059737823425045742498537500028294114594226635107421609291915777655612883194079 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17693206692531959316417990386687709333038623398903424930047714655108735317479297805034874165783364930911032495869188518706590396435747063356389318467234724171999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanH0) + ((q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P02AtanUp - q11EdgeS005G001082P02AtanDown)) = N3.frac (17693206692531959316417990386687709333038623398903424930047714655108735317479297805034874165783364930911032495869188518706590396435747063356389318467234724171999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G001082P02AtanSeries.lo = N3.frac (17693206692376806979178547293007219603706074649187937532884057443479563754860010453368410862509860324737550944394943134288349291048337898996696024532183462326049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78c560761d5a61a1
  have hBridge52 : q11EdgeS005G001082P02AtanSeries.hi = N3.frac (17693206692531959316417990386687709333038623398903424930047714655108735317479297805034874165783364930911032495869188518706590396435747063356389318467234724171999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf9269e1c8612d5b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17693206692376806979178547293007219603706074649187937532884057443479563754860010453368410862509860324737550944394943134288349291048337898996696024532183462326049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17693206692376806979178547293007219603706074649187937532884057443479563754860010453368410862509860324737550944394943134288349291048337898996696024532183462326049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanH0) - ((q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanP6) / (13 : Rat))) = q11EdgeS005G001082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17693206692531959316417990386687709333038623398903424930047714655108735317479297805034874165783364930911032495869188518706590396435747063356389318467234724171999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17693206692531959316417990386687709333038623398903424930047714655108735317479297805034874165783364930911032495869188518706590396435747063356389318467234724171999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanH0) + ((q11EdgeS005G001082P02AtanDown * q11EdgeS005G001082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P02AtanUp - q11EdgeS005G001082P02AtanDown)) = q11EdgeS005G001082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fcfe6fa2601a84c1 : q11EdgeS005G001082P02AtanShifted.lo = N3.frac (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c52f323c49eebe2e : q11EdgeS005G001082P02AtanShifted.hi = N3.frac (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanShifted_exact : atanS q11EdgeS005G001082P02AtanReduced = q11EdgeS005G001082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082P02AtanReduced q11EdgeS005G001082P02AtanRatio q11EdgeS005G001082P02AtanIndex q11EdgeS005G001082P02AtanSeries q11EdgeS005G001082P02AtanShifted
    q11EdgeS005G001082P02AtanIndex_exact q11EdgeS005G001082P02AtanRatio_exact q11EdgeS005G001082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P02AtanSeries.lo = N3.frac (17693206692376806979178547293007219603706074649187937532884057443479563754860010453368410862509860324737550944394943134288349291048337898996696024532183462326049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78c560761d5a61a1
  have hBridge9 : q11EdgeS005G001082P02AtanSeries.hi = N3.frac (17693206692531959316417990386687709333038623398903424930047714655108735317479297805034874165783364930911032495869188518706590396435747063356389318467234724171999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf9269e1c8612d5b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17693206692376806979178547293007219603706074649187937532884057443479563754860010453368410862509860324737550944394943134288349291048337898996696024532183462326049 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G001082P02AtanSeries.lo) = N3.frac (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17693206692531959316417990386687709333038623398903424930047714655108735317479297805034874165783364930911032495869188518706590396435747063356389318467234724171999 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G001082P02AtanSeries.hi) = N3.frac (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082P02AtanShifted.lo = N3.frac (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcfe6fa2601a84c1
  have hBridge21 : q11EdgeS005G001082P02AtanShifted.hi = N3.frac (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c52f323c49eebe2e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G001082P02AtanSeries.lo) = q11EdgeS005G001082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G001082P02AtanSeries.hi) = q11EdgeS005G001082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3f5c7728ad6011af : q11EdgeS005G001082P02AtanPositive.lo = N3.frac (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2fee38ae581c805b : q11EdgeS005G001082P02AtanPositive.hi = N3.frac (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P02AtanPositive_exact : atanP q11EdgeS005G001082P02AtanMagnitude = q11EdgeS005G001082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082P02AtanMagnitude q11EdgeS005G001082P02AtanReduced q11EdgeS005G001082P02AtanShifted q11EdgeS005G001082P02AtanPositive
    q11EdgeS005G001082P02AtanReduced_exact q11EdgeS005G001082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P02AtanMagnitude = N3.frac (7833551590793449112741) (8276051446850000000000) := by simp only [q11EdgeS005G001082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (7833551590793449112741 : Int) * 1 ≤ (1 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G001082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P02AtanShifted.lo = N3.frac (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcfe6fa2601a84c1
  have hBridge10 : q11EdgeS005G001082P02AtanShifted.hi = N3.frac (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c52f323c49eebe2e
  have hBridge11 : q11EdgeS005G001082P02AtanPositive.lo = N3.frac (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f5c7728ad6011af
  have hBridge12 : q11EdgeS005G001082P02AtanPositive.hi = N3.frac (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fee38ae581c805b
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G001082P02AtanShifted.lo = q11EdgeS005G001082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G001082P02AtanShifted.hi = q11EdgeS005G001082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G001082P02AtanValue_exact : atanI q11EdgeS005G001082P02AtanArgument = q11EdgeS005G001082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082P02AtanArgument q11EdgeS005G001082P02AtanMagnitude q11EdgeS005G001082P02AtanPositive q11EdgeS005G001082P02AtanValue
    q11EdgeS005G001082P02AtanMagnitude_exact q11EdgeS005G001082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P02AtanArgument = N3.frac (7833551590793449112741) (8276051446850000000000) := by simp only [q11EdgeS005G001082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8276051446850000000000 ≤ (7833551590793449112741 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P02AtanPositive.lo = N3.frac (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f5c7728ad6011af
  have hBridge10 : q11EdgeS005G001082P02AtanPositive.hi = N3.frac (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fee38ae581c805b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (833360532533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12687913892622032034185593065169706865311421499690431260250012268566912794810180503156184959384780130432423012620017726171120260963404594844035370166225221751779390051355459584 rfl
  have hInt13 : (11175771802550427275577926103084556693570479538218881695384913159347009001253942680401798201930041224363571208115928201415245449307118348427976300488816065923799963964258294609 : Int) * 1099511627776 < ((833360532533 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2057074100646139019288819924190213515848442596710554083977473699022121891094676029315505171497255145453746056032576613689898871147536158164682982360118970248220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS005G001082P02AtanPositive.lo) = N3.frac (833360532533) 1099511627776 := root129_rdn_cert (833360532533 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((833360532535 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14211827632884774870638362403366506828615452926740188885662333124527946296470684345724105110280899002856067857967036912139852219281432687516927470137078835057545094519718936575 rfl
  have hInt17 : (11175771802565223755508236876836843736821348203004533672532931812089075304383365264451592370366242159213063462466689900579895151528104122657487024929369242799507466191296357551 : Int) * 1099511627776 ≤ (833360532535 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 533160360383396182836050585993413552544411169660796458565152843061088389434172186747585020601136273030101210685557427721166912829508065491790882389265356942454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS005G001082P02AtanPositive.hi) = N3.frac (833360532535) 1099511627776 := root129_rup_cert (833360532535 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082P02AtanValue.lo = N3.frac (833360532533) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082P02AtanValue.hi = N3.frac (833360532535) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (833360532533 : Int) * 1099511627776 = (833360532533 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082P02AtanPositive.lo) = q11EdgeS005G001082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (833360532535 : Int) * 1099511627776 = (833360532535 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082P02AtanPositive.hi) = q11EdgeS005G001082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082P02 : EV := ⟨⟨((115535239061 : Rat) / 549755813888), ((231070478127 : Rat) / 1099511627776)⟩, ⟨((13863043317 : Rat) / 34359738368), ((443617386145 : Rat) / 1099511627776)⟩, ⟨((833360532533 : Rat) / 1099511627776), ((833360532535 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G001082P02AtU_exact : edge q11EdgeS005G001082P02U q11EdgeS005G001082Y = q11EdgeS005G001082P02 := by
  refine q11Edge082_exact q11EdgeS005G001082P02U q11EdgeS005G001082Y q11EdgeS005G001082P02LogArgument q11EdgeS005G001082P02AtanArgument q11EdgeS005G001082P02LogValue q11EdgeS005G001082P02AtanValue q11EdgeS005G001082P02
    q11EdgeS005G001082P02LogArgument_exact q11EdgeS005G001082P02AtanArgument_exact q11EdgeS005G001082P02LogValue_exact q11EdgeS005G001082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P02U = N3.frac (7833551590793449112741) (7612193800686790045000) := by simp only [q11EdgeS005G001082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 7612193800686790045000 ≤ (7833551590793449112741 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082P02LogValue.lo = N3.frac (13863043317) (17179869184) := by simp only [q11EdgeS005G001082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082P02LogValue.hi = N3.frac (443617386145) (549755813888) := by simp only [q11EdgeS005G001082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (13863043317 : Int) * (34359738368 : Int) = (13863043317 : Int) * 2 * 17179869184 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.lo) = N3.frac (13863043317) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (443617386145 : Int) * (1099511627776 : Int) = (443617386145 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.hi) = N3.frac (443617386145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082P02AtanValue.lo = N3.frac (833360532533) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082P02AtanValue.hi = N3.frac (833360532535) (1099511627776) := by simp only [q11EdgeS005G001082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((13863043317 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-20496695051 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.lo) - (1 : Rat)) = N3.frac (-20496695051) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (261552987398109644659946946560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7833551590793449112741 : Int) * (-20496695051 : Int) * (261552987398109644659946946560000 : Int) = (-160561918122769265592338795744791 : Int) * 7612193800686790045000 * 34359738368 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.lo) - (1 : Rat))) = N3.frac (-160561918122769265592338795744791) (261552987398109644659946946560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (833360532533 : Int) * (13077649369905482232997347328 : Int) = (10776460376589720539642265625 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082P02AtanValue.lo) = N3.frac (10776460376589720539642265625) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (261552987398109644659946946560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (261552987398109644659946946560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-160561918122769265592338795744791 : Int) * 13077649369905482232997347328 + (10776460376589720539642265625 : Int) * 261552987398109644659946946560000) * (261552987398109644659946946560000 : Int) = (54967289409025145200506516755209 : Int) * 261552987398109644659946946560000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P02AtanValue.lo)) = N3.frac (54967289409025145200506516755209) (261552987398109644659946946560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((443617386145 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-655894241631 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.hi) - (1 : Rat)) = N3.frac (-655894241631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (7833551590793449112741 : Int) * (-655894241631 : Int) * (8369695596739508629118302289920000 : Int) = (-5137981379920782947364048014720571 : Int) * 7612193800686790045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.hi) - (1 : Rat))) = N3.frac (-5137981379920782947364048014720571) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (833360532535 : Int) * (13077649369905482232997347328 : Int) = (10776460376615583200413671875 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082P02AtanValue.hi) = N3.frac (10776460376615583200413671875) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8369695596739508629118302289920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-5137981379920782947364048014720571 : Int) * 13077649369905482232997347328 + (10776460376615583200413671875 : Int) * 8369695596739508629118302289920000) * (8369695596739508629118302289920000 : Int) = (1758953261113190300900701985279429 : Int) * 8369695596739508629118302289920000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P02AtanValue.hi)) = N3.frac (1758953261113190300900701985279429) (8369695596739508629118302289920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (261552987398109644659946946560000 : Nat) := by decide +kernel
  have hInt79 : (231070478122 : Int) * 261552987398109644659946946560000 ≤ (54967289409025145200506516755209 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (54967289409025145200506516755209 : Int) * 1099511627776 < ((231070478122 : Int)+1) * 261552987398109644659946946560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P02AtanValue.lo))) = N3.frac (231070478122) 1099511627776 := root129_rdn_cert (231070478122 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8369695596739508629118302289920000 : Nat) := by decide +kernel
  have hInt83 : ((231070478127 : Int)-1) * 8369695596739508629118302289920000 < (1758953261113190300900701985279429 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1758953261113190300900701985279429 : Int) * 1099511627776 ≤ (231070478127 : Int) * 8369695596739508629118302289920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P02AtanValue.hi))) = N3.frac (231070478127) 1099511627776 := root129_rup_cert (231070478127 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082P02.g.lo = N3.frac (115535239061) (549755813888) := by simp only [q11EdgeS005G001082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (231070478122 : Int) * 549755813888 = (115535239061 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P02AtanValue.lo))) = q11EdgeS005G001082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082P02.g.hi = N3.frac (231070478127) (1099511627776) := by simp only [q11EdgeS005G001082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (231070478127 : Int) * 1099511627776 = (231070478127 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P02AtanValue.hi))) = q11EdgeS005G001082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082P02.l.lo = N3.frac (13863043317) (34359738368) := by simp only [q11EdgeS005G001082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (13863043317 : Int) * 34359738368 = (13863043317 : Int) * 34359738368 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.lo) = q11EdgeS005G001082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082P02.l.hi = N3.frac (443617386145) (1099511627776) := by simp only [q11EdgeS005G001082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (443617386145 : Int) * 1099511627776 = (443617386145 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P02LogValue.hi) = q11EdgeS005G001082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082P02.a.lo = N3.frac (833360532533) (1099511627776) := by simp only [q11EdgeS005G001082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (833360532533 : Int) * 1099511627776 = (833360532533 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082P02AtanValue.lo = q11EdgeS005G001082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082P02.a.hi = N3.frac (833360532535) (1099511627776) := by simp only [q11EdgeS005G001082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (833360532535 : Int) * 1099511627776 = (833360532535 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082P02AtanValue.hi = q11EdgeS005G001082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082P02_exact : edge (q11EdgeS005G001082X - pinnedEdge 2) q11EdgeS005G001082Y = q11EdgeS005G001082P02 := by
  rw [q11EdgeS005G001082P02U_exact]
  exact q11EdgeS005G001082P02AtU_exact

end Li2Lean.P0.Q11Data
end
