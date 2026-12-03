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

def q11EdgeS005G001082P00U : Rat := ((9736600040965146623991 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082P00LogArgument : Rat := ((163294407908630473291367279125081224736768081 : Rat) / 57945494459214397845373122565911102025000000)
def q11EdgeS005G001082P00AtanArgument : Rat := ((9736600040965146623991 : Rat) / 8276051446850000000000)
theorem q11EdgeS005G001082P00U_exact : q11EdgeS005G001082X - pinnedEdge 0 = q11EdgeS005G001082P00U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 32 - (8 : Int) * 7612193800686790045000) * (7612193800686790045000 : Int) = (9736600040965146623991 : Int) * 7612193800686790045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X - pinnedEdge 0) = N3.frac (9736600040965146623991) (7612193800686790045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082P00U = N3.frac (9736600040965146623991) (7612193800686790045000) := by simp only [q11EdgeS005G001082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9736600040965146623991 : Int) * 7612193800686790045000 = (9736600040965146623991 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X - pinnedEdge 0) = q11EdgeS005G001082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082P00LogArgument_exact : q11EdgeS005G001082P00U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082P00LogArgument := by
  have hBridge1 : q11EdgeS005G001082P00U = N3.frac (9736600040965146623991) (7612193800686790045000) := by simp only [q11EdgeS005G001082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9736600040965146623991 : Int) * (9736600040965146623991 : Int) * (57945494459214397845373122565911102025000000 : Int) = (94801380357722494916444779125081224736768081 : Int) * 7612193800686790045000 * 7612193800686790045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P00U * q11EdgeS005G001082P00U) = N3.frac (94801380357722494916444779125081224736768081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00U ^ 2) = (q11EdgeS005G001082P00U * q11EdgeS005G001082P00U) := pow_two q11EdgeS005G001082P00U
  have hBridge8 : (q11EdgeS005G001082P00U ^ 2) = N3.frac (94801380357722494916444779125081224736768081) (57945494459214397845373122565911102025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((94801380357722494916444779125081224736768081 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 57945494459214397845373122565911102025000000) * (57945494459214397845373122565911102025000000 : Int) = (163294407908630473291367279125081224736768081 : Int) * 57945494459214397845373122565911102025000000 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082P00U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (163294407908630473291367279125081224736768081) (57945494459214397845373122565911102025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082P00LogArgument = N3.frac (163294407908630473291367279125081224736768081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (163294407908630473291367279125081224736768081 : Int) * 57945494459214397845373122565911102025000000 = (163294407908630473291367279125081224736768081 : Int) * 57945494459214397845373122565911102025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082P00U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082P00AtanArgument_exact : q11EdgeS005G001082P00U / q11EdgeS005G001082Y = q11EdgeS005G001082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G001082P00U = N3.frac (9736600040965146623991) (7612193800686790045000) := by simp only [q11EdgeS005G001082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (9736600040965146623991 : Int) * 1522438760137358009 * (8276051446850000000000 : Int) = (9736600040965146623991 : Int) * 7612193800686790045000 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P00U / q11EdgeS005G001082Y) = N3.frac (9736600040965146623991) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082P00AtanArgument = N3.frac (9736600040965146623991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9736600040965146623991 : Int) * 8276051446850000000000 = (9736600040965146623991 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P00U / q11EdgeS005G001082Y) = q11EdgeS005G001082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082P00LogK : Int := 2
def q11EdgeS005G001082P00LogDown : Rat := ((387312469075 : Rat) / 549755813888)
def q11EdgeS005G001082P00LogUp : Rat := ((774624938151 : Rat) / 1099511627776)
def q11EdgeS005G001082P00LogY : Rat := ((-162443344813 : Rat) / 937068282963)
theorem q11EdgeS005G001082P00LogK_exact : logRed q11EdgeS005G001082P00LogArgument = q11EdgeS005G001082P00LogK := by
  have hBridge1 : q11EdgeS005G001082P00LogArgument = N3.frac (163294407908630473291367279125081224736768081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57945494459214397845373122565911102025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (27070880762957341150146581857544665341166321 : Int) * 163294407908630473291367279125081224736768081 + (-76287612816276682479961542777012268233334185 : Int) * 57945494459214397845373122565911102025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082P00LogArgument.num = (163294407908630473291367279125081224736768081 : Int) ∧ q11EdgeS005G001082P00LogArgument.den = (57945494459214397845373122565911102025000000 : Nat) := N3.canonical hInt2 (27070880762957341150146581857544665341166321) (-76287612816276682479961542777012268233334185) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 163294407908630473291367279125081224736768081 := by decide +kernel
  have hInt6 : (163294407908630473291367279125081224736768081 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 163294407908630473291367279125081224736768081 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (163294407908630473291367279125081224736768081 : Int) * 1 * (115890988918428795690746245131822204050000000 : Int) = (163294407908630473291367279125081224736768081 : Int) * 57945494459214397845373122565911102025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P00LogArgument / pow2z (1 : Int)) = N3.frac (163294407908630473291367279125081224736768081) (115890988918428795690746245131822204050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (115890988918428795690746245131822204050000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 115890988918428795690746245131822204050000000 < (163294407908630473291367279125081224736768081 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G001082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 163294407908630473291367279125081224736768081 : Int) - (Nat.log2 57945494459214397845373122565911102025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G001082P00LogArgument (1) he hBridge42
theorem q11EdgeS005G001082P00LogDown_exact : rdn (q11EdgeS005G001082P00LogArgument / pow2z q11EdgeS005G001082P00LogK) = q11EdgeS005G001082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G001082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P00LogArgument = N3.frac (163294407908630473291367279125081224736768081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (231781977836857591381492490263644408100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (163294407908630473291367279125081224736768081 : Int) * 1 * (231781977836857591381492490263644408100000000 : Int) = (163294407908630473291367279125081224736768081 : Int) * 57945494459214397845373122565911102025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P00LogArgument / pow2z q11EdgeS005G001082P00LogK) = N3.frac (163294407908630473291367279125081224736768081) (231781977836857591381492490263644408100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (231781977836857591381492490263644408100000000 : Nat) := by decide +kernel
  have hInt17 : (774624938150 : Int) * 231781977836857591381492490263644408100000000 ≤ (163294407908630473291367279125081224736768081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (163294407908630473291367279125081224736768081 : Int) * 1099511627776 < ((774624938150 : Int)+1) * 231781977836857591381492490263644408100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082P00LogArgument / pow2z q11EdgeS005G001082P00LogK)) = N3.frac (774624938150) 1099511627776 := root129_rdn_cert (774624938150 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P00LogDown = N3.frac (387312469075) (549755813888) := by simp only [q11EdgeS005G001082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (774624938150 : Int) * 549755813888 = (387312469075 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082P00LogArgument / pow2z q11EdgeS005G001082P00LogK)) = q11EdgeS005G001082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P00LogUp_exact : rup (q11EdgeS005G001082P00LogArgument / pow2z q11EdgeS005G001082P00LogK) = q11EdgeS005G001082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G001082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P00LogArgument = N3.frac (163294407908630473291367279125081224736768081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57945494459214397845373122565911102025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (231781977836857591381492490263644408100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (163294407908630473291367279125081224736768081 : Int) * 1 * (231781977836857591381492490263644408100000000 : Int) = (163294407908630473291367279125081224736768081 : Int) * 57945494459214397845373122565911102025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P00LogArgument / pow2z q11EdgeS005G001082P00LogK) = N3.frac (163294407908630473291367279125081224736768081) (231781977836857591381492490263644408100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (231781977836857591381492490263644408100000000 : Nat) := by decide +kernel
  have hInt17 : ((774624938151 : Int)-1) * 231781977836857591381492490263644408100000000 < (163294407908630473291367279125081224736768081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (163294407908630473291367279125081224736768081 : Int) * 1099511627776 ≤ (774624938151 : Int) * 231781977836857591381492490263644408100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082P00LogArgument / pow2z q11EdgeS005G001082P00LogK)) = N3.frac (774624938151) 1099511627776 := root129_rup_cert (774624938151 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P00LogUp = N3.frac (774624938151) (1099511627776) := by simp only [q11EdgeS005G001082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (774624938151 : Int) * 1099511627776 = (774624938151 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082P00LogArgument / pow2z q11EdgeS005G001082P00LogK)) = q11EdgeS005G001082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P00LogY_exact : logCoordinate q11EdgeS005G001082P00LogDown = q11EdgeS005G001082P00LogY := by
  have hBridge1 : q11EdgeS005G001082P00LogDown = N3.frac (387312469075) (549755813888) := by simp only [q11EdgeS005G001082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((387312469075 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-162443344813 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082P00LogDown - (1 : Rat)) = N3.frac (-162443344813) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((387312469075 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (937068282963 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P00LogDown + (1 : Rat)) = N3.frac (937068282963) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-162443344813 : Int) * 549755813888 * (937068282963 : Int) = (-162443344813 : Int) * 549755813888 * (937068282963 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082P00LogDown - (1 : Rat)) / (q11EdgeS005G001082P00LogDown + (1 : Rat))) = N3.frac (-162443344813) (937068282963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082P00LogDown = ((q11EdgeS005G001082P00LogDown - (1 : Rat)) / (q11EdgeS005G001082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082P00LogDown = N3.frac (-162443344813) (937068282963) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-162443344813 : Int) * 937068282963 = (-162443344813 : Int) * 937068282963 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082P00LogDown = q11EdgeS005G001082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082P00LogH0 : Rat := ((203039803395630591988733572976964119132910942751258543168943421587485735231529576209423946642362597710259594595358980506988 : Rat) / 200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865)
def q11EdgeS005G001082P00LogH1 : Rat := ((77703268628951664096840682555381935206615562126715018425912391253054631530351960418383943767333867 : Rat) / 228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585)
def q11EdgeS005G001082P00LogH2 : Rat := ((53279506995443127732887675314341976601667616535904263839250293510348558688 : Rat) / 260668264604442580286090620889626838734839330459121839500190416607210057465)
def q11EdgeS005G001082P00LogH3 : Rat := ((8684712827234256269216102734415489349135112446631 : Rat) / 59371179817244810149757499116829015567263136218397)
def q11EdgeS005G001082P00LogH4 : Rat := ((1099617466528199146966420 : Rat) / 9659066636287475396653059)
def q11EdgeS005G001082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P00LogP1 : Rat := ((26387840274035214004969 : Rat) / 878096966935225036059369)
def q11EdgeS005G001082P00LogP2 : Rat := ((696318114327994838153060868669157956756690961 : Rat) / 771054283340841690256590897621156046328092678161)
def q11EdgeS005G001082P00LogP3 : Rat := ((18374331180804518785417402086967959349183635344353839316624651385209 : Rat) / 677060427544006702041793820492537243467115144049667115584910173005740409)
def q11EdgeS005G001082P00LogP4 : Rat := ((484858916341294490316529788652872110503812322452136042166862173687617786145452642459103521 : Rat) / 594524707858258979310780618996183612298707067344360616522475211246874218317719428274857526341921)
def q11EdgeS005G001082P00LogP5 : Rat := ((12794379639855881305158134064416865485684335991255352655033960843894831590479068374417153038087313805767779395849 : Rat) / 522050342738387959119979306836235832469924798801693519267420975671470747778199430537583695176663641416930032015549507849)
def q11EdgeS005G001082P00LogP6 : Rat := ((337616046341885181608228651438434386126256835388295999414539512323209277303711699437385210301689091551877262747943799507131522503973681 : Rat) / 458410822546073149246500683763666273652493006069663388945098445179776494526682031066433020970232310196912288950119711593505246242594466295487281)
theorem q11EdgeS005G001082P00LogH6_exact : hsum (q11EdgeS005G001082P00LogY ^ 2) 6 0 = q11EdgeS005G001082P00LogH6 := by
  have hBridge1 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge8 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082P00LogH5_exact : hsum (q11EdgeS005G001082P00LogY ^ 2) 5 1 = q11EdgeS005G001082P00LogH5 := by
  have hBridge1 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge8 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26387840274035214004969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 878096966935225036059369 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH6)) = q11EdgeS005G001082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P00LogY ^ 2) 5 0 q11EdgeS005G001082P00LogH6 q11EdgeS005G001082P00LogH5 q11EdgeS005G001082P00LogH6_exact hBridge32
theorem q11EdgeS005G001082P00LogH4_exact : hsum (q11EdgeS005G001082P00LogY ^ 2) 4 2 = q11EdgeS005G001082P00LogH4 := by
  have hBridge1 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge8 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P00LogH4 = N3.frac (1099617466528199146966420) (9659066636287475396653059) := by simp only [q11EdgeS005G001082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9659066636287475396653059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26387840274035214004969 : Int) * (1 : Int) * (9659066636287475396653059 : Int) = (26387840274035214004969 : Int) * 878096966935225036059369 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH5) = N3.frac (26387840274035214004969) (9659066636287475396653059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9659066636287475396653059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9659066636287475396653059 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9659066636287475396653059 + (26387840274035214004969 : Int) * 9) * (9659066636287475396653059 : Int) = (1099617466528199146966420 : Int) * 9 * 9659066636287475396653059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH5)) = N3.frac (1099617466528199146966420) (9659066636287475396653059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9659066636287475396653059 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9659066636287475396653059 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1099617466528199146966420 : Int) * 9659066636287475396653059 = (1099617466528199146966420 : Int) * 9659066636287475396653059 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH5)) = q11EdgeS005G001082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P00LogY ^ 2) 4 1 q11EdgeS005G001082P00LogH5 q11EdgeS005G001082P00LogH4 q11EdgeS005G001082P00LogH5_exact hBridge32
theorem q11EdgeS005G001082P00LogH3_exact : hsum (q11EdgeS005G001082P00LogY ^ 2) 3 3 = q11EdgeS005G001082P00LogH3 := by
  have hBridge1 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge8 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P00LogH3 = N3.frac (8684712827234256269216102734415489349135112446631) (59371179817244810149757499116829015567263136218397) := by simp only [q11EdgeS005G001082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P00LogH4 = N3.frac (1099617466528199146966420) (9659066636287475396653059) := by simp only [q11EdgeS005G001082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9659066636287475396653059 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8481597116749258592822499873832716509609019459771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26387840274035214004969 : Int) * (1099617466528199146966420 : Int) * (8481597116749258592822499873832716509609019459771 : Int) = (29016530069285382341943265797538977075156140980 : Int) * 878096966935225036059369 * 9659066636287475396653059 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH4) = N3.frac (29016530069285382341943265797538977075156140980) (8481597116749258592822499873832716509609019459771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8481597116749258592822499873832716509609019459771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (59371179817244810149757499116829015567263136218397 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8481597116749258592822499873832716509609019459771 + (29016530069285382341943265797538977075156140980 : Int) * 7) * (59371179817244810149757499116829015567263136218397 : Int) = (8684712827234256269216102734415489349135112446631 : Int) * 7 * 8481597116749258592822499873832716509609019459771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH4)) = N3.frac (8684712827234256269216102734415489349135112446631) (59371179817244810149757499116829015567263136218397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59371179817244810149757499116829015567263136218397 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59371179817244810149757499116829015567263136218397 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8684712827234256269216102734415489349135112446631 : Int) * 59371179817244810149757499116829015567263136218397 = (8684712827234256269216102734415489349135112446631 : Int) * 59371179817244810149757499116829015567263136218397 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH4)) = q11EdgeS005G001082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P00LogY ^ 2) 3 2 q11EdgeS005G001082P00LogH4 q11EdgeS005G001082P00LogH3 q11EdgeS005G001082P00LogH4_exact hBridge32
theorem q11EdgeS005G001082P00LogH2_exact : hsum (q11EdgeS005G001082P00LogY ^ 2) 2 4 = q11EdgeS005G001082P00LogH2 := by
  have hBridge1 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge8 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P00LogH2 = N3.frac (53279506995443127732887675314341976601667616535904263839250293510348558688) (260668264604442580286090620889626838734839330459121839500190416607210057465) := by simp only [q11EdgeS005G001082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P00LogH3 = N3.frac (8684712827234256269216102734415489349135112446631) (59371179817244810149757499116829015567263136218397) := by simp only [q11EdgeS005G001082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59371179817244810149757499116829015567263136218397 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52133652920888516057218124177925367746967866091824367900038083321442011493 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26387840274035214004969 : Int) * (8684712827234256269216102734415489349135112446631 : Int) * (52133652920888516057218124177925367746967866091824367900038083321442011493 : Int) = (229170814910922335133910227283321770939950088815979187842442037781309439 : Int) * 878096966935225036059369 * 59371179817244810149757499116829015567263136218397 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH3) = N3.frac (229170814910922335133910227283321770939950088815979187842442037781309439) (52133652920888516057218124177925367746967866091824367900038083321442011493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52133652920888516057218124177925367746967866091824367900038083321442011493 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (260668264604442580286090620889626838734839330459121839500190416607210057465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52133652920888516057218124177925367746967866091824367900038083321442011493 + (229170814910922335133910227283321770939950088815979187842442037781309439 : Int) * 5) * (260668264604442580286090620889626838734839330459121839500190416607210057465 : Int) = (53279506995443127732887675314341976601667616535904263839250293510348558688 : Int) * 5 * 52133652920888516057218124177925367746967866091824367900038083321442011493 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH3)) = N3.frac (53279506995443127732887675314341976601667616535904263839250293510348558688) (260668264604442580286090620889626838734839330459121839500190416607210057465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260668264604442580286090620889626838734839330459121839500190416607210057465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (260668264604442580286090620889626838734839330459121839500190416607210057465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53279506995443127732887675314341976601667616535904263839250293510348558688 : Int) * 260668264604442580286090620889626838734839330459121839500190416607210057465 = (53279506995443127732887675314341976601667616535904263839250293510348558688 : Int) * 260668264604442580286090620889626838734839330459121839500190416607210057465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH3)) = q11EdgeS005G001082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P00LogY ^ 2) 2 3 q11EdgeS005G001082P00LogH3 q11EdgeS005G001082P00LogH2 q11EdgeS005G001082P00LogH3_exact hBridge32
theorem q11EdgeS005G001082P00LogH1_exact : hsum (q11EdgeS005G001082P00LogY ^ 2) 1 5 = q11EdgeS005G001082P00LogH1 := by
  have hBridge1 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge8 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P00LogH1 = N3.frac (77703268628951664096840682555381935206615562126715018425912391253054631530351960418383943767333867) (228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585) := by simp only [q11EdgeS005G001082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P00LogH2 = N3.frac (53279506995443127732887675314341976601667616535904263839250293510348558688) (260668264604442580286090620889626838734839330459121839500190416607210057465) := by simp only [q11EdgeS005G001082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (260668264604442580286090620889626838734839330459121839500190416607210057465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26387840274035214004969 : Int) * (53279506995443127732887675314341976601667616535904263839250293510348558688 : Int) * (228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 : Int) = (1405931120475095085290503117538371628281488484188739305528072476372440179577967123110561220120672 : Int) * 878096966935225036059369 * 260668264604442580286090620889626838734839330459121839500190416607210057465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH2) = N3.frac (1405931120475095085290503117538371628281488484188739305528072476372440179577967123110561220120672) (228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 + (1405931120475095085290503117538371628281488484188739305528072476372440179577967123110561220120672 : Int) * 3) * (228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 : Int) = (77703268628951664096840682555381935206615562126715018425912391253054631530351960418383943767333867 : Int) * 3 * 228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH2)) = N3.frac (77703268628951664096840682555381935206615562126715018425912391253054631530351960418383943767333867) (228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (77703268628951664096840682555381935206615562126715018425912391253054631530351960418383943767333867 : Int) * 228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 = (77703268628951664096840682555381935206615562126715018425912391253054631530351960418383943767333867 : Int) * 228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH2)) = q11EdgeS005G001082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P00LogY ^ 2) 1 4 q11EdgeS005G001082P00LogH2 q11EdgeS005G001082P00LogH1 q11EdgeS005G001082P00LogH2_exact hBridge32
theorem q11EdgeS005G001082P00LogH0_exact : hsum (q11EdgeS005G001082P00LogY ^ 2) 0 6 = q11EdgeS005G001082P00LogH0 := by
  have hBridge1 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge8 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P00LogH0 = N3.frac (203039803395630591988733572976964119132910942751258543168943421587485735231529576209423946642362597710259594595358980506988) (200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865) := by simp only [q11EdgeS005G001082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P00LogH1 = N3.frac (77703268628951664096840682555381935206615562126715018425912391253054631530351960418383943767333867) (228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585) := by simp only [q11EdgeS005G001082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26387840274035214004969 : Int) * (77703268628951664096840682555381935206615562126715018425912391253054631530351960418383943767333867 : Int) * (200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 : Int) = (2050421441351227727541539845013323631989895212606538250986345953969497336922795452454223999347095764741532269372419985123 : Int) * 878096966935225036059369 * 228892012525429707034650538313530690735002220927578837361152956330046574052321979885820147641639585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH1) = N3.frac (2050421441351227727541539845013323631989895212606538250986345953969497336922795452454223999347095764741532269372419985123) (200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 + (2050421441351227727541539845013323631989895212606538250986345953969497336922795452454223999347095764741532269372419985123 : Int) * 1) * (200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 : Int) = (203039803395630591988733572976964119132910942751258543168943421587485735231529576209423946642362597710259594595358980506988 : Int) * 1 * 200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH1)) = N3.frac (203039803395630591988733572976964119132910942751258543168943421587485735231529576209423946642362597710259594595358980506988) (200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (203039803395630591988733572976964119132910942751258543168943421587485735231529576209423946642362597710259594595358980506988 : Int) * 200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 = (203039803395630591988733572976964119132910942751258543168943421587485735231529576209423946642362597710259594595358980506988 : Int) * 200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P00LogY ^ 2) * q11EdgeS005G001082P00LogH1)) = q11EdgeS005G001082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P00LogY ^ 2) 0 5 q11EdgeS005G001082P00LogH1 q11EdgeS005G001082P00LogH0 q11EdgeS005G001082P00LogH1_exact hBridge32
theorem q11EdgeS005G001082P00LogP0_exact : (q11EdgeS005G001082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P00LogP0 := by
  have hBridge1 : q11EdgeS005G001082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082P00LogP1_exact : (q11EdgeS005G001082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P00LogP1 := by
  have hBridge1 : q11EdgeS005G001082P00LogP1 = N3.frac (26387840274035214004969) (878096966935225036059369) := by simp only [q11EdgeS005G001082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge10 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (26387840274035214004969 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 1 * 878096966935225036059369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P00LogP0 * (q11EdgeS005G001082P00LogY ^ 2)) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26387840274035214004969 : Int) * 878096966935225036059369 = (26387840274035214004969 : Int) * 878096966935225036059369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P00LogP0 * (q11EdgeS005G001082P00LogY ^ 2)) = q11EdgeS005G001082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P00LogY ^ 2) 0 q11EdgeS005G001082P00LogP0 q11EdgeS005G001082P00LogP1 q11EdgeS005G001082P00LogP0_exact hBridge19
theorem q11EdgeS005G001082P00LogP2_exact : (q11EdgeS005G001082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P00LogP2 := by
  have hBridge1 : q11EdgeS005G001082P00LogP2 = N3.frac (696318114327994838153060868669157956756690961) (771054283340841690256590897621156046328092678161) := by simp only [q11EdgeS005G001082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P00LogP1 = N3.frac (26387840274035214004969) (878096966935225036059369) := by simp only [q11EdgeS005G001082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge10 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge9.trans hBridge8
  have hInt11 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (771054283340841690256590897621156046328092678161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26387840274035214004969 : Int) * (26387840274035214004969 : Int) * (771054283340841690256590897621156046328092678161 : Int) = (696318114327994838153060868669157956756690961 : Int) * 878096966935225036059369 * 878096966935225036059369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P00LogP1 * (q11EdgeS005G001082P00LogY ^ 2)) = N3.frac (696318114327994838153060868669157956756690961) (771054283340841690256590897621156046328092678161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (771054283340841690256590897621156046328092678161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (771054283340841690256590897621156046328092678161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (696318114327994838153060868669157956756690961 : Int) * 771054283340841690256590897621156046328092678161 = (696318114327994838153060868669157956756690961 : Int) * 771054283340841690256590897621156046328092678161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P00LogP1 * (q11EdgeS005G001082P00LogY ^ 2)) = q11EdgeS005G001082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P00LogY ^ 2) 1 q11EdgeS005G001082P00LogP1 q11EdgeS005G001082P00LogP2 q11EdgeS005G001082P00LogP1_exact hBridge19
theorem q11EdgeS005G001082P00LogP3_exact : (q11EdgeS005G001082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P00LogP3 := by
  have hBridge1 : q11EdgeS005G001082P00LogP3 = N3.frac (18374331180804518785417402086967959349183635344353839316624651385209) (677060427544006702041793820492537243467115144049667115584910173005740409) := by simp only [q11EdgeS005G001082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P00LogP2 = N3.frac (696318114327994838153060868669157956756690961) (771054283340841690256590897621156046328092678161) := by simp only [q11EdgeS005G001082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge10 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge9.trans hBridge8
  have hInt11 : (771054283340841690256590897621156046328092678161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (677060427544006702041793820492537243467115144049667115584910173005740409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (696318114327994838153060868669157956756690961 : Int) * (26387840274035214004969 : Int) * (677060427544006702041793820492537243467115144049667115584910173005740409 : Int) = (18374331180804518785417402086967959349183635344353839316624651385209 : Int) * 771054283340841690256590897621156046328092678161 * 878096966935225036059369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P00LogP2 * (q11EdgeS005G001082P00LogY ^ 2)) = N3.frac (18374331180804518785417402086967959349183635344353839316624651385209) (677060427544006702041793820492537243467115144049667115584910173005740409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (677060427544006702041793820492537243467115144049667115584910173005740409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (677060427544006702041793820492537243467115144049667115584910173005740409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18374331180804518785417402086967959349183635344353839316624651385209 : Int) * 677060427544006702041793820492537243467115144049667115584910173005740409 = (18374331180804518785417402086967959349183635344353839316624651385209 : Int) * 677060427544006702041793820492537243467115144049667115584910173005740409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P00LogP2 * (q11EdgeS005G001082P00LogY ^ 2)) = q11EdgeS005G001082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P00LogY ^ 2) 2 q11EdgeS005G001082P00LogP2 q11EdgeS005G001082P00LogP3 q11EdgeS005G001082P00LogP2_exact hBridge19
theorem q11EdgeS005G001082P00LogP4_exact : (q11EdgeS005G001082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P00LogP4 := by
  have hBridge1 : q11EdgeS005G001082P00LogP4 = N3.frac (484858916341294490316529788652872110503812322452136042166862173687617786145452642459103521) (594524707858258979310780618996183612298707067344360616522475211246874218317719428274857526341921) := by simp only [q11EdgeS005G001082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P00LogP3 = N3.frac (18374331180804518785417402086967959349183635344353839316624651385209) (677060427544006702041793820492537243467115144049667115584910173005740409) := by simp only [q11EdgeS005G001082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge10 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge9.trans hBridge8
  have hInt11 : (677060427544006702041793820492537243467115144049667115584910173005740409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (594524707858258979310780618996183612298707067344360616522475211246874218317719428274857526341921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18374331180804518785417402086967959349183635344353839316624651385209 : Int) * (26387840274035214004969 : Int) * (594524707858258979310780618996183612298707067344360616522475211246874218317719428274857526341921 : Int) = (484858916341294490316529788652872110503812322452136042166862173687617786145452642459103521 : Int) * 677060427544006702041793820492537243467115144049667115584910173005740409 * 878096966935225036059369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P00LogP3 * (q11EdgeS005G001082P00LogY ^ 2)) = N3.frac (484858916341294490316529788652872110503812322452136042166862173687617786145452642459103521) (594524707858258979310780618996183612298707067344360616522475211246874218317719428274857526341921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594524707858258979310780618996183612298707067344360616522475211246874218317719428274857526341921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (594524707858258979310780618996183612298707067344360616522475211246874218317719428274857526341921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (484858916341294490316529788652872110503812322452136042166862173687617786145452642459103521 : Int) * 594524707858258979310780618996183612298707067344360616522475211246874218317719428274857526341921 = (484858916341294490316529788652872110503812322452136042166862173687617786145452642459103521 : Int) * 594524707858258979310780618996183612298707067344360616522475211246874218317719428274857526341921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P00LogP3 * (q11EdgeS005G001082P00LogY ^ 2)) = q11EdgeS005G001082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P00LogY ^ 2) 3 q11EdgeS005G001082P00LogP3 q11EdgeS005G001082P00LogP4 q11EdgeS005G001082P00LogP3_exact hBridge19
theorem q11EdgeS005G001082P00LogP5_exact : (q11EdgeS005G001082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P00LogP5 := by
  have hBridge1 : q11EdgeS005G001082P00LogP5 = N3.frac (12794379639855881305158134064416865485684335991255352655033960843894831590479068374417153038087313805767779395849) (522050342738387959119979306836235832469924798801693519267420975671470747778199430537583695176663641416930032015549507849) := by simp only [q11EdgeS005G001082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P00LogP4 = N3.frac (484858916341294490316529788652872110503812322452136042166862173687617786145452642459103521) (594524707858258979310780618996183612298707067344360616522475211246874218317719428274857526341921) := by simp only [q11EdgeS005G001082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge10 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge9.trans hBridge8
  have hInt11 : (594524707858258979310780618996183612298707067344360616522475211246874218317719428274857526341921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (522050342738387959119979306836235832469924798801693519267420975671470747778199430537583695176663641416930032015549507849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (484858916341294490316529788652872110503812322452136042166862173687617786145452642459103521 : Int) * (26387840274035214004969 : Int) * (522050342738387959119979306836235832469924798801693519267420975671470747778199430537583695176663641416930032015549507849 : Int) = (12794379639855881305158134064416865485684335991255352655033960843894831590479068374417153038087313805767779395849 : Int) * 594524707858258979310780618996183612298707067344360616522475211246874218317719428274857526341921 * 878096966935225036059369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P00LogP4 * (q11EdgeS005G001082P00LogY ^ 2)) = N3.frac (12794379639855881305158134064416865485684335991255352655033960843894831590479068374417153038087313805767779395849) (522050342738387959119979306836235832469924798801693519267420975671470747778199430537583695176663641416930032015549507849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522050342738387959119979306836235832469924798801693519267420975671470747778199430537583695176663641416930032015549507849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (522050342738387959119979306836235832469924798801693519267420975671470747778199430537583695176663641416930032015549507849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12794379639855881305158134064416865485684335991255352655033960843894831590479068374417153038087313805767779395849 : Int) * 522050342738387959119979306836235832469924798801693519267420975671470747778199430537583695176663641416930032015549507849 = (12794379639855881305158134064416865485684335991255352655033960843894831590479068374417153038087313805767779395849 : Int) * 522050342738387959119979306836235832469924798801693519267420975671470747778199430537583695176663641416930032015549507849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P00LogP4 * (q11EdgeS005G001082P00LogY ^ 2)) = q11EdgeS005G001082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P00LogY ^ 2) 4 q11EdgeS005G001082P00LogP4 q11EdgeS005G001082P00LogP5 q11EdgeS005G001082P00LogP4_exact hBridge19
theorem q11EdgeS005G001082P00LogP6_exact : (q11EdgeS005G001082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P00LogP6 := by
  have hBridge1 : q11EdgeS005G001082P00LogP6 = N3.frac (337616046341885181608228651438434386126256835388295999414539512323209277303711699437385210301689091551877262747943799507131522503973681) (458410822546073149246500683763666273652493006069663388945098445179776494526682031066433020970232310196912288950119711593505246242594466295487281) := by simp only [q11EdgeS005G001082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P00LogP5 = N3.frac (12794379639855881305158134064416865485684335991255352655033960843894831590479068374417153038087313805767779395849) (522050342738387959119979306836235832469924798801693519267420975671470747778199430537583695176663641416930032015549507849) := by simp only [q11EdgeS005G001082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge10 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge9.trans hBridge8
  have hInt11 : (522050342738387959119979306836235832469924798801693519267420975671470747778199430537583695176663641416930032015549507849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (458410822546073149246500683763666273652493006069663388945098445179776494526682031066433020970232310196912288950119711593505246242594466295487281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12794379639855881305158134064416865485684335991255352655033960843894831590479068374417153038087313805767779395849 : Int) * (26387840274035214004969 : Int) * (458410822546073149246500683763666273652493006069663388945098445179776494526682031066433020970232310196912288950119711593505246242594466295487281 : Int) = (337616046341885181608228651438434386126256835388295999414539512323209277303711699437385210301689091551877262747943799507131522503973681 : Int) * 522050342738387959119979306836235832469924798801693519267420975671470747778199430537583695176663641416930032015549507849 * 878096966935225036059369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P00LogP5 * (q11EdgeS005G001082P00LogY ^ 2)) = N3.frac (337616046341885181608228651438434386126256835388295999414539512323209277303711699437385210301689091551877262747943799507131522503973681) (458410822546073149246500683763666273652493006069663388945098445179776494526682031066433020970232310196912288950119711593505246242594466295487281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (458410822546073149246500683763666273652493006069663388945098445179776494526682031066433020970232310196912288950119711593505246242594466295487281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (458410822546073149246500683763666273652493006069663388945098445179776494526682031066433020970232310196912288950119711593505246242594466295487281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (337616046341885181608228651438434386126256835388295999414539512323209277303711699437385210301689091551877262747943799507131522503973681 : Int) * 458410822546073149246500683763666273652493006069663388945098445179776494526682031066433020970232310196912288950119711593505246242594466295487281 = (337616046341885181608228651438434386126256835388295999414539512323209277303711699437385210301689091551877262747943799507131522503973681 : Int) * 458410822546073149246500683763666273652493006069663388945098445179776494526682031066433020970232310196912288950119711593505246242594466295487281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P00LogP5 * (q11EdgeS005G001082P00LogY ^ 2)) = q11EdgeS005G001082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P00LogY ^ 2) 5 q11EdgeS005G001082P00LogP5 q11EdgeS005G001082P00LogP6 q11EdgeS005G001082P00LogP5_exact hBridge19
def q11EdgeS005G001082P00LogPositive : QI := ⟨((142393893945 : Rat) / 137438953472), ((1139151152141 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082P00LogPositive_exact : logPos q11EdgeS005G001082P00LogArgument q11EdgeS005G001082P00LogK = q11EdgeS005G001082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082P00LogArgument q11EdgeS005G001082P00LogK q11EdgeS005G001082P00LogDown q11EdgeS005G001082P00LogUp q11EdgeS005G001082P00LogY q11EdgeS005G001082P00LogH0 q11EdgeS005G001082P00LogP6 q11EdgeS005G001082P00LogPositive
    q11EdgeS005G001082P00LogDown_exact q11EdgeS005G001082P00LogUp_exact q11EdgeS005G001082P00LogY_exact q11EdgeS005G001082P00LogH0_exact q11EdgeS005G001082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P00LogDown = N3.frac (387312469075) (549755813888) := by simp only [q11EdgeS005G001082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P00LogUp = N3.frac (774624938151) (1099511627776) := by simp only [q11EdgeS005G001082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P00LogY = N3.frac (-162443344813) (937068282963) := by simp only [q11EdgeS005G001082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082P00LogH0 = N3.frac (203039803395630591988733572976964119132910942751258543168943421587485735231529576209423946642362597710259594595358980506988) (200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865) := by simp only [q11EdgeS005G001082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P00LogP6 = N3.frac (337616046341885181608228651438434386126256835388295999414539512323209277303711699437385210301689091551877262747943799507131522503973681) (458410822546073149246500683763666273652493006069663388945098445179776494526682031066433020970232310196912288950119711593505246242594466295487281) := by simp only [q11EdgeS005G001082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (387312469075 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (937068282963 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-162443344813 : Int) * 1 < (0 : Int) * 937068282963 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G001082P00LogY) = N3.frac (162443344813) (937068282963) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-162443344813) (937068282963))
  have hInt18 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-162443344813 : Int) * (203039803395630591988733572976964119132910942751258543168943421587485735231529576209423946642362597710259594595358980506988 : Int) * (188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995 : Int) = (-32982464793760148511997163206286481310236262849763594417704721945823973133934181337595215664524621052822103592595490080012797240053244 : Int) * 937068282963 * 200989381954279364261192033131950795500921047538652004917957075633516237894606780756969722643015501945518062325986560521865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogH0) = N3.frac (-32982464793760148511997163206286481310236262849763594417704721945823973133934181337595215664524621052822103592595490080012797240053244) (188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-32982464793760148511997163206286481310236262849763594417704721945823973133934181337595215664524621052822103592595490080012797240053244 : Int) * (188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995 : Int) = (-65964929587520297023994326412572962620472525699527188835409443891647946267868362675190431329049242105644207185190980160025594480106488 : Int) * 1 * 188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogH0)) = N3.frac (-65964929587520297023994326412572962620472525699527188835409443891647946267868362675190431329049242105644207185190980160025594480106488) (188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (458410822546073149246500683763666273652493006069663388945098445179776494526682031066433020970232310196912288950119711593505246242594466295487281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (429562242374905253922616432970624207537294107742065809042167035899614143578225098240887814745620563251445395030802796096226725719080503885837641802075493603 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (162443344813 : Int) * (337616046341885181608228651438434386126256835388295999414539512323209277303711699437385210301689091551877262747943799507131522503973681 : Int) * (429562242374905253922616432970624207537294107742065809042167035899614143578225098240887814745620563251445395030802796096226725719080503885837641802075493603 : Int) = (54843479830316641840440612703759585426383522463979147777404488125931947335807374516449383820143800855282323470018834530082305362654665825359866653 : Int) * 937068282963 * 458410822546073149246500683763666273652493006069663388945098445179776494526682031066433020970232310196912288950119711593505246242594466295487281 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G001082P00LogY) * q11EdgeS005G001082P00LogP6) = N3.frac (54843479830316641840440612703759585426383522463979147777404488125931947335807374516449383820143800855282323470018834530082305362654665825359866653) (429562242374905253922616432970624207537294107742065809042167035899614143578225098240887814745620563251445395030802796096226725719080503885837641802075493603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (937068282963 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-162443344813 : Int) * (-162443344813 : Int) * (878096966935225036059369 : Int) = (26387840274035214004969 : Int) * 937068282963 * 937068282963 := by decide +kernel
  have hBridge37 : (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) = N3.frac (26387840274035214004969) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G001082P00LogY ^ 2) = (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogY) := pow_two q11EdgeS005G001082P00LogY
  have hBridge39 : (q11EdgeS005G001082P00LogY ^ 2) = N3.frac (26387840274035214004969) (878096966935225036059369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 878096966935225036059369 - (26387840274035214004969 : Int) * 1) * (878096966935225036059369 : Int) = (851709126661189822054400 : Int) * 1 * 878096966935225036059369 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G001082P00LogY ^ 2)) = N3.frac (851709126661189822054400) (878096966935225036059369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (429562242374905253922616432970624207537294107742065809042167035899614143578225098240887814745620563251445395030802796096226725719080503885837641802075493603 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (878096966935225036059369 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (416653394871299685717878454108445900553269046009974964269640324250222371602165194553316597633935465135653076574048275567523881560913830341020763105840332800 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (851709126661189822054400 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (54843479830316641840440612703759585426383522463979147777404488125931947335807374516449383820143800855282323470018834530082305362654665825359866653 : Int) * 878096966935225036059369 * (416653394871299685717878454108445900553269046009974964269640324250222371602165194553316597633935465135653076574048275567523881560913830341020763105840332800 : Int) = (54843479830316641840440612703759585426383522463979147777404488125931947335807374516449383820143800855282323470018834530082305362654665825359866653 : Int) * 429562242374905253922616432970624207537294107742065809042167035899614143578225098240887814745620563251445395030802796096226725719080503885837641802075493603 * (851709126661189822054400 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G001082P00LogY) * q11EdgeS005G001082P00LogP6) / ((1 : Rat) - (q11EdgeS005G001082P00LogY ^ 2))) = N3.frac (54843479830316641840440612703759585426383522463979147777404488125931947335807374516449383820143800855282323470018834530082305362654665825359866653) (416653394871299685717878454108445900553269046009974964269640324250222371602165194553316597633935465135653076574048275567523881560913830341020763105840332800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (416653394871299685717878454108445900553269046009974964269640324250222371602165194553316597633935465135653076574048275567523881560913830341020763105840332800 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (208326697435649842858939227054222950276634523004987482134820162125111185801082597276658298816967732567826538287024137783761940780456915170510381552920166400 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (54843479830316641840440612703759585426383522463979147777404488125931947335807374516449383820143800855282323470018834530082305362654665825359866653 : Int) * (208326697435649842858939227054222950276634523004987482134820162125111185801082597276658298816967732567826538287024137783761940780456915170510381552920166400 : Int) = (54843479830316641840440612703759585426383522463979147777404488125931947335807374516449383820143800855282323470018834530082305362654665825359866653 : Int) * 1 * 416653394871299685717878454108445900553269046009974964269640324250222371602165194553316597633935465135653076574048275567523881560913830341020763105840332800 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G001082P00LogY) * q11EdgeS005G001082P00LogP6) / ((1 : Rat) - (q11EdgeS005G001082P00LogY ^ 2)))) = N3.frac (54843479830316641840440612703759585426383522463979147777404488125931947335807374516449383820143800855282323470018834530082305362654665825359866653) (208326697435649842858939227054222950276634523004987482134820162125111185801082597276658298816967732567826538287024137783761940780456915170510381552920166400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G001082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G001082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G001082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G001082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((774624938151 : Int) * 549755813888 - (387312469075 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G001082P00LogUp - q11EdgeS005G001082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (774624938150 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (387312469075 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (774624938150 : Int) = (1 : Int) * 1099511627776 * (387312469075 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P00LogUp - q11EdgeS005G001082P00LogDown) / q11EdgeS005G001082P00LogDown) = N3.frac (1) (774624938150) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (208326697435649842858939227054222950276634523004987482134820162125111185801082597276658298816967732567826538287024137783761940780456915170510381552920166400 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2291593671792148271448331497596452453042979753054862303483021783376223043811908570043241286986645058246091921157265515621381348585026066875614197082121830400 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-65964929587520297023994326412572962620472525699527188835409443891647946267868362675190431329049242105644207185190980160025594480106488 : Int) * 208326697435649842858939227054222950276634523004987482134820162125111185801082597276658298816967732567826538287024137783761940780456915170510381552920166400 - (54843479830316641840440612703759585426383522463979147777404488125931947335807374516449383820143800855282323470018834530082305362654665825359866653 : Int) * 188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995) * (2291593671792148271448331497596452453042979753054862303483021783376223043811908570043241286986645058246091921157265515621381348585026066875614197082121830400 : Int) = (-802613323021189603010199911074193539349321606039414355760314170942885763556467016184746254887231685462271504408505660596397598276179143730068062385857518143 : Int) * 188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995 * 208326697435649842858939227054222950276634523004987482134820162125111185801082597276658298816967732567826538287024137783761940780456915170510381552920166400 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P00LogY) * q11EdgeS005G001082P00LogP6) / ((1 : Rat) - (q11EdgeS005G001082P00LogY ^ 2))))) = N3.frac (-802613323021189603010199911074193539349321606039414355760314170942885763556467016184746254887231685462271504408505660596397598276179143730068062385857518143) (2291593671792148271448331497596452453042979753054862303483021783376223043811908570043241286986645058246091921157265515621381348585026066875614197082121830400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G001082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2291593671792148271448331497596452453042979753054862303483021783376223043811908570043241286986645058246091921157265515621381348585026066875614197082121830400 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (43708680568545308522192602111748742161616892872903104848537860553287945629347010994782281627400303997918928549905119240214945766163369500648769323008000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-802613323021189603010199911074193539349321606039414355760314170942885763556467016184746254887231685462271504408505660596397598276179143730068062385857518143 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2291593671792148271448331497596452453042979753054862303483021783376223043811908570043241286986645058246091921157265515621381348585026066875614197082121830400) * (43708680568545308522192602111748742161616892872903104848537860553287945629347010994782281627400303997918928549905119240214945766163369500648769323008000000000000000000000 : Int) = (45284463160749261726412931308530376941917251290437582935004225351504783225622471879539365390507684195114321581003190097405877616899744524791126878058797535849189715660797 : Int) * 2291593671792148271448331497596452453042979753054862303483021783376223043811908570043241286986645058246091921157265515621381348585026066875614197082121830400 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P00LogY) * q11EdgeS005G001082P00LogP6) / ((1 : Rat) - (q11EdgeS005G001082P00LogY ^ 2))))) + ((q11EdgeS005G001082P00LogK : Rat) * L2.lo)) = N3.frac (45284463160749261726412931308530376941917251290437582935004225351504783225622471879539365390507684195114321581003190097405877616899744524791126878058797535849189715660797) (43708680568545308522192602111748742161616892872903104848537860553287945629347010994782281627400303997918928549905119240214945766163369500648769323008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (208326697435649842858939227054222950276634523004987482134820162125111185801082597276658298816967732567826538287024137783761940780456915170510381552920166400 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (763864557264049423816110499198817484347659917684954101161007261125407681270636190014413762328881686082030640385755171873793782861675355625204732360707276800 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-65964929587520297023994326412572962620472525699527188835409443891647946267868362675190431329049242105644207185190980160025594480106488 : Int) * 208326697435649842858939227054222950276634523004987482134820162125111185801082597276658298816967732567826538287024137783761940780456915170510381552920166400 + (54843479830316641840440612703759585426383522463979147777404488125931947335807374516449383820143800855282323470018834530082305362654665825359866653 : Int) * 188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995) * (763864557264049423816110499198817484347659917684954101161007261125407681270636190014413762328881686082030640385755171873793782861675355625204732360707276800 : Int) = (-267537773938211015581077930194833353288870242219658953850924306613329008261988058265661338508448413806369295197431514751994412871456141917221804742646817259 : Int) * 188340775041691141238258445542572139154650031502071931624047468549635786498078610201990607392068878612678196637315044243238116768485995 * 208326697435649842858939227054222950276634523004987482134820162125111185801082597276658298816967732567826538287024137783761940780456915170510381552920166400 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P00LogY) * q11EdgeS005G001082P00LogP6) / ((1 : Rat) - (q11EdgeS005G001082P00LogY ^ 2))))) = N3.frac (-267537773938211015581077930194833353288870242219658953850924306613329008261988058265661338508448413806369295197431514751994412871456141917221804742646817259) (763864557264049423816110499198817484347659917684954101161007261125407681270636190014413762328881686082030640385755171873793782861675355625204732360707276800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (763864557264049423816110499198817484347659917684954101161007261125407681270636190014413762328881686082030640385755171873793782861675355625204732360707276800 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (774624938150 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (109123508180578489116587214171259640621094273954993443023001037303629668752948027144916251761268812297432948626536453124827683265953622232172104622958182400 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-267537773938211015581077930194833353288870242219658953850924306613329008261988058265661338508448413806369295197431514751994412871456141917221804742646817259 : Int) * 774624938150 + (1 : Int) * 763864557264049423816110499198817484347659917684954101161007261125407681270636190014413762328881686082030640385755171873793782861675355625204732360707276800) * (109123508180578489116587214171259640621094273954993443023001037303629668752948027144916251761268812297432948626536453124827683265953622232172104622958182400 : Int) = (-38219681991032129523730395972753937093167930559116016780923572517647955599732646276411181409098345854726826803064545130138277706944063675351899454866886141 : Int) * 763864557264049423816110499198817484347659917684954101161007261125407681270636190014413762328881686082030640385755171873793782861675355625204732360707276800 * 774624938150 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P00LogY) * q11EdgeS005G001082P00LogP6) / ((1 : Rat) - (q11EdgeS005G001082P00LogY ^ 2))))) + ((q11EdgeS005G001082P00LogUp - q11EdgeS005G001082P00LogDown) / q11EdgeS005G001082P00LogDown)) = N3.frac (-38219681991032129523730395972753937093167930559116016780923572517647955599732646276411181409098345854726826803064545130138277706944063675351899454866886141) (109123508180578489116587214171259640621094273954993443023001037303629668752948027144916251761268812297432948626536453124827683265953622232172104622958182400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G001082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (109123508180578489116587214171259640621094273954993443023001037303629668752948027144916251761268812297432948626536453124827683265953622232172104622958182400 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2081365741359300405818695338654702007696042517757290707073231454918473601397476714037251506066681142758044216662148535248330750769684261935655682048000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-38219681991032129523730395972753937093167930559116016780923572517647955599732646276411181409098345854726826803064545130138277706944063675351899454866886141 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 109123508180578489116587214171259640621094273954993443023001037303629668752948027144916251761268812297432948626536453124827683265953622232172104622958182400) * (2081365741359300405818695338654702007696042517757290707073231454918473601397476714037251506066681142758044216662148535248330750769684261935655682048000000000000000000000 : Int) = (2156403008753282252918609506496813259622558331943025912738758847997177123431762460640369026156506777065735196998435934120232015949050960831678453531893816959999834840503 : Int) * 109123508180578489116587214171259640621094273954993443023001037303629668752948027144916251761268812297432948626536453124827683265953622232172104622958182400 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P00LogY) * q11EdgeS005G001082P00LogP6) / ((1 : Rat) - (q11EdgeS005G001082P00LogY ^ 2))))) + ((q11EdgeS005G001082P00LogUp - q11EdgeS005G001082P00LogDown) / q11EdgeS005G001082P00LogDown)) + ((q11EdgeS005G001082P00LogK : Rat) * L2.hi)) = N3.frac (2156403008753282252918609506496813259622558331943025912738758847997177123431762460640369026156506777065735196998435934120232015949050960831678453531893816959999834840503) (2081365741359300405818695338654702007696042517757290707073231454918473601397476714037251506066681142758044216662148535248330750769684261935655682048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (43708680568545308522192602111748742161616892872903104848537860553287945629347010994782281627400303997918928549905119240214945766163369500648769323008000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1139151151560 : Int) * 43708680568545308522192602111748742161616892872903104848537860553287945629347010994782281627400303997918928549905119240214945766163369500648769323008000000000000000000000 ≤ (45284463160749261726412931308530376941917251290437582935004225351504783225622471879539365390507684195114321581003190097405877616899744524791126878058797535849189715660797 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (45284463160749261726412931308530376941917251290437582935004225351504783225622471879539365390507684195114321581003190097405877616899744524791126878058797535849189715660797 : Int) * 1099511627776 < ((1139151151560 : Int)+1) * 43708680568545308522192602111748742161616892872903104848537860553287945629347010994782281627400303997918928549905119240214945766163369500648769323008000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P00LogY) * q11EdgeS005G001082P00LogP6) / ((1 : Rat) - (q11EdgeS005G001082P00LogY ^ 2))))) + ((q11EdgeS005G001082P00LogK : Rat) * L2.lo))) = N3.frac (1139151151560) 1099511627776 := root129_rdn_cert (1139151151560 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2081365741359300405818695338654702007696042517757290707073231454918473601397476714037251506066681142758044216662148535248330750769684261935655682048000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1139151152141 : Int)-1) * 2081365741359300405818695338654702007696042517757290707073231454918473601397476714037251506066681142758044216662148535248330750769684261935655682048000000000000000000000 < (2156403008753282252918609506496813259622558331943025912738758847997177123431762460640369026156506777065735196998435934120232015949050960831678453531893816959999834840503 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2156403008753282252918609506496813259622558331943025912738758847997177123431762460640369026156506777065735196998435934120232015949050960831678453531893816959999834840503 : Int) * 1099511627776 ≤ (1139151152141 : Int) * 2081365741359300405818695338654702007696042517757290707073231454918473601397476714037251506066681142758044216662148535248330750769684261935655682048000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P00LogY) * q11EdgeS005G001082P00LogP6) / ((1 : Rat) - (q11EdgeS005G001082P00LogY ^ 2))))) + ((q11EdgeS005G001082P00LogUp - q11EdgeS005G001082P00LogDown) / q11EdgeS005G001082P00LogDown)) + ((q11EdgeS005G001082P00LogK : Rat) * L2.hi))) = N3.frac (1139151152141) 1099511627776 := root129_rup_cert (1139151152141 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G001082P00LogPositive.lo = N3.frac (142393893945) (137438953472) := by simp only [q11EdgeS005G001082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G001082P00LogPositive.hi = N3.frac (1139151152141) (1099511627776) := by simp only [q11EdgeS005G001082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1139151151560 : Int) * 137438953472 = (142393893945 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P00LogY) * q11EdgeS005G001082P00LogP6) / ((1 : Rat) - (q11EdgeS005G001082P00LogY ^ 2))))) + ((q11EdgeS005G001082P00LogK : Rat) * L2.lo))) = q11EdgeS005G001082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1139151152141 : Int) * 1099511627776 = (1139151152141 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G001082P00LogY * q11EdgeS005G001082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P00LogY) * q11EdgeS005G001082P00LogP6) / ((1 : Rat) - (q11EdgeS005G001082P00LogY ^ 2))))) + ((q11EdgeS005G001082P00LogUp - q11EdgeS005G001082P00LogDown) / q11EdgeS005G001082P00LogDown)) + ((q11EdgeS005G001082P00LogK : Rat) * L2.hi))) = q11EdgeS005G001082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G001082P00LogValue : QI := ⟨((142393893945 : Rat) / 137438953472), ((1139151152141 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082P00LogValue_exact : logI q11EdgeS005G001082P00LogArgument = q11EdgeS005G001082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082P00LogArgument q11EdgeS005G001082P00LogK q11EdgeS005G001082P00LogPositive q11EdgeS005G001082P00LogValue q11EdgeS005G001082P00LogK_exact q11EdgeS005G001082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P00LogArgument = N3.frac (163294407908630473291367279125081224736768081) (57945494459214397845373122565911102025000000) := by simp only [q11EdgeS005G001082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57945494459214397845373122565911102025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57945494459214397845373122565911102025000000 < (163294407908630473291367279125081224736768081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P00LogPositive.lo = N3.frac (142393893945) (137438953472) := by simp only [q11EdgeS005G001082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082P00LogPositive.hi = N3.frac (1139151152141) (1099511627776) := by simp only [q11EdgeS005G001082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082P00LogValue.lo = N3.frac (142393893945) (137438953472) := by simp only [q11EdgeS005G001082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082P00LogValue.hi = N3.frac (1139151152141) (1099511627776) := by simp only [q11EdgeS005G001082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (142393893945 : Int) * 137438953472 = (142393893945 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P00LogPositive.lo = q11EdgeS005G001082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1139151152141 : Int) * 1099511627776 = (1139151152141 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082P00LogPositive.hi = q11EdgeS005G001082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082P00AtanMagnitude : Rat := ((9736600040965146623991 : Rat) / 8276051446850000000000)
def q11EdgeS005G001082P00AtanReduced : Rat := ((8276051446850000000000 : Rat) / 9736600040965146623991)
def q11EdgeS005G001082P00AtanRatio : Rat := ((3894405664504560128027 : Rat) / 63774554504410586495964)
def q11EdgeS005G001082P00AtanDown : Rat := ((16785473237 : Rat) / 274877906944)
def q11EdgeS005G001082P00AtanUp : Rat := ((67141892949 : Rat) / 1099511627776)
def q11EdgeS005G001082P00AtanIndex : Nat := 3
theorem q11EdgeS005G001082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082P00AtanArgument = q11EdgeS005G001082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082P00AtanArgument = N3.frac (9736600040965146623991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8276051446850000000000 ≤ (9736600040965146623991 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P00AtanMagnitude = N3.frac (9736600040965146623991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9736600040965146623991 : Int) * 8276051446850000000000 = (9736600040965146623991 : Int) * 8276051446850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P00AtanArgument = q11EdgeS005G001082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082P00AtanMagnitude = q11EdgeS005G001082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G001082P00AtanMagnitude = N3.frac (9736600040965146623991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8276051446850000000000 < (9736600040965146623991 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G001082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9736600040965146623991 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9736600040965146623991 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8276051446850000000000 * (9736600040965146623991 : Int) = (8276051446850000000000 : Int) * 1 * (9736600040965146623991 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G001082P00AtanMagnitude) = N3.frac (8276051446850000000000) (9736600040965146623991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G001082P00AtanReduced = N3.frac (8276051446850000000000) (9736600040965146623991) := by simp only [q11EdgeS005G001082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (9736600040965146623991 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9736600040965146623991 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8276051446850000000000 : Int) * 9736600040965146623991 = (8276051446850000000000 : Int) * 9736600040965146623991 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G001082P00AtanMagnitude) = q11EdgeS005G001082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G001082P00AtanIndex_exact : atIdx q11EdgeS005G001082P00AtanReduced = q11EdgeS005G001082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G001082P00AtanReduced = N3.frac (8276051446850000000000) (9736600040965146623991) := by simp only [q11EdgeS005G001082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9736600040965146623991 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9736600040965146623991 ≤ (8276051446850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (9736600040965146623991 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 9736600040965146623991 ≤ (8276051446850000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (9736600040965146623991 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 9736600040965146623991 ≤ (8276051446850000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G001082P00AtanIndex]
theorem q11EdgeS005G001082P00AtanRatio_exact : (q11EdgeS005G001082P00AtanReduced - (q11EdgeS005G001082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082P00AtanReduced * ((q11EdgeS005G001082P00AtanIndex : Rat) / 4)) = q11EdgeS005G001082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G001082P00AtanReduced = N3.frac (8276051446850000000000) (9736600040965146623991) := by simp only [q11EdgeS005G001082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G001082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G001082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G001082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9736600040965146623991 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38946400163860586495964 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8276051446850000000000 : Int) * 4 - (3 : Int) * 9736600040965146623991) * (38946400163860586495964 : Int) = (3894405664504560128027 : Int) * 9736600040965146623991 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082P00AtanReduced - ((q11EdgeS005G001082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3894405664504560128027) (38946400163860586495964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9736600040965146623991 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3245533346988382207997 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8276051446850000000000 : Int) * (3 : Int) * (3245533346988382207997 : Int) = (2069012861712500000000 : Int) * 9736600040965146623991 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P00AtanReduced * ((q11EdgeS005G001082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2069012861712500000000) (3245533346988382207997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3245533346988382207997 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3245533346988382207997 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3245533346988382207997 + (2069012861712500000000 : Int) * 1) * (3245533346988382207997 : Int) = (5314546208700882207997 : Int) * 1 * 3245533346988382207997 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082P00AtanReduced * ((q11EdgeS005G001082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5314546208700882207997) (3245533346988382207997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (38946400163860586495964 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3245533346988382207997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63774554504410586495964 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5314546208700882207997 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3894405664504560128027 : Int) * 3245533346988382207997 * (63774554504410586495964 : Int) = (3894405664504560128027 : Int) * 38946400163860586495964 * (5314546208700882207997 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082P00AtanReduced - ((q11EdgeS005G001082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P00AtanReduced * ((q11EdgeS005G001082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3894405664504560128027) (63774554504410586495964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082P00AtanRatio = N3.frac (3894405664504560128027) (63774554504410586495964) := by simp only [q11EdgeS005G001082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (63774554504410586495964 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (63774554504410586495964 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3894405664504560128027 : Int) * 63774554504410586495964 = (3894405664504560128027 : Int) * 63774554504410586495964 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082P00AtanReduced - ((q11EdgeS005G001082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P00AtanReduced * ((q11EdgeS005G001082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082P00AtanDown_exact : rdn q11EdgeS005G001082P00AtanRatio = q11EdgeS005G001082P00AtanDown := by
  have hBridge1 : q11EdgeS005G001082P00AtanRatio = N3.frac (3894405664504560128027) (63774554504410586495964) := by simp only [q11EdgeS005G001082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (63774554504410586495964 : Nat) := by decide +kernel
  have hInt3 : (67141892948 : Int) * 63774554504410586495964 ≤ (3894405664504560128027 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3894405664504560128027 : Int) * 1099511627776 < ((67141892948 : Int)+1) * 63774554504410586495964 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082P00AtanRatio) = N3.frac (67141892948) 1099511627776 := root129_rdn_cert (67141892948 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (67141892948 : Int) * 274877906944 = (16785473237 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082P00AtanRatio) = q11EdgeS005G001082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082P00AtanUp_exact : rup q11EdgeS005G001082P00AtanRatio = q11EdgeS005G001082P00AtanUp := by
  have hBridge1 : q11EdgeS005G001082P00AtanRatio = N3.frac (3894405664504560128027) (63774554504410586495964) := by simp only [q11EdgeS005G001082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (63774554504410586495964 : Nat) := by decide +kernel
  have hInt3 : ((67141892949 : Int)-1) * 63774554504410586495964 < (3894405664504560128027 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3894405664504560128027 : Int) * 1099511627776 ≤ (67141892949 : Int) * 63774554504410586495964 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082P00AtanRatio) = N3.frac (67141892949) 1099511627776 := root129_rup_cert (67141892949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P00AtanUp = N3.frac (67141892949) (1099511627776) := by simp only [q11EdgeS005G001082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (67141892949 : Int) * 1099511627776 = (67141892949 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082P00AtanRatio) = q11EdgeS005G001082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082P00AtanH0 : Rat := ((8522414238170295163140847406702230179081053291824845886722460063418434253317365751935846119980726700739790652074142653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G001082P00AtanH1 : Rat := ((37560423839060008463655012729208844531263936078178557683284549812919178798138174985340097509723 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G001082P00AtanH2 : Rat := ((298137973368201364504229874197004791117441491015545514710194210680578253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G001082P00AtanH3 : Rat := ((563555866269099204939427891557986192451732321679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G001082P00AtanH4 : Rat := ((828600731978947168286975 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G001082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P00AtanP1 : Rat := ((281752111790043258169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G001082P00AtanP2 : Rat := ((79384252498149033165035839296289185232561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G001082P00AtanP3 : Rat := ((22366680784227507177806098915828385175039879738641852428040809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G001082P00AtanP4 : Rat := ((6301859544689881012811584554716223229569146534890874157777510793132843359654618721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G001082P00AtanP5 : Rat := ((1775562234920614462908686451592884793793986712164971139090943392765571318816255974246521287868263581849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G001082P00AtanP6 : Rat := ((500268409303532015500167247313277248179725457685286971731653708452462046017989170186652133398954987171837965895470169374481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G001082P00AtanH6_exact : hsum (-q11EdgeS005G001082P00AtanDown ^ 2) 6 0 = q11EdgeS005G001082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge8 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (-281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082P00AtanH5_exact : hsum (-q11EdgeS005G001082P00AtanDown ^ 2) 5 1 = q11EdgeS005G001082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge8 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (-281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-281752111790043258169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH6)) = q11EdgeS005G001082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P00AtanDown ^ 2) 5 0 q11EdgeS005G001082P00AtanH6 q11EdgeS005G001082P00AtanH5 q11EdgeS005G001082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_393fbf1cd025e26c : q11EdgeS005G001082P00AtanH4 = N3.frac (828600731978947168286975) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanH4_exact : hsum (-q11EdgeS005G001082P00AtanDown ^ 2) 4 2 = q11EdgeS005G001082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge8 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (-281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P00AtanH4 = N3.frac (828600731978947168286975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_393fbf1cd025e26c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-281752111790043258169 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-281752111790043258169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH5) = N3.frac (-281752111790043258169) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-281752111790043258169 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828600731978947168286975 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH5)) = N3.frac (828600731978947168286975) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828600731978947168286975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828600731978947168286975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH5)) = q11EdgeS005G001082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P00AtanDown ^ 2) 4 1 q11EdgeS005G001082P00AtanH5 q11EdgeS005G001082P00AtanH4 q11EdgeS005G001082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f9ca13a3ac982cfd : q11EdgeS005G001082P00AtanH3 = N3.frac (563555866269099204939427891557986192451732321679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanH3_exact : hsum (-q11EdgeS005G001082P00AtanDown ^ 2) 3 3 = q11EdgeS005G001082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge8 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (-281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P00AtanH3 = N3.frac (563555866269099204939427891557986192451732321679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f9ca13a3ac982cfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P00AtanH4 = N3.frac (828600731978947168286975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_393fbf1cd025e26c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-281752111790043258169 : Int) * (828600731978947168286975 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-233460006065843994236193192001983079405048775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH4) = N3.frac (-233460006065843994236193192001983079405048775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-233460006065843994236193192001983079405048775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563555866269099204939427891557986192451732321679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH4)) = N3.frac (563555866269099204939427891557986192451732321679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563555866269099204939427891557986192451732321679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563555866269099204939427891557986192451732321679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH4)) = q11EdgeS005G001082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P00AtanDown ^ 2) 3 2 q11EdgeS005G001082P00AtanH4 q11EdgeS005G001082P00AtanH3 q11EdgeS005G001082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_31ede8a90935108e : q11EdgeS005G001082P00AtanH2 = N3.frac (298137973368201364504229874197004791117441491015545514710194210680578253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanH2_exact : hsum (-q11EdgeS005G001082P00AtanDown ^ 2) 2 4 = q11EdgeS005G001082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge8 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (-281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P00AtanH2 = N3.frac (298137973368201364504229874197004791117441491015545514710194210680578253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_31ede8a90935108e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P00AtanH3 = N3.frac (563555866269099204939427891557986192451732321679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f9ca13a3ac982cfd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-281752111790043258169 : Int) * (563555866269099204939427891557986192451732321679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-158783055432985907807597817573774758369433268316870592056523952545751 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH3) = N3.frac (-158783055432985907807597817573774758369433268316870592056523952545751) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-158783055432985907807597817573774758369433268316870592056523952545751 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298137973368201364504229874197004791117441491015545514710194210680578253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH3)) = N3.frac (298137973368201364504229874197004791117441491015545514710194210680578253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298137973368201364504229874197004791117441491015545514710194210680578253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298137973368201364504229874197004791117441491015545514710194210680578253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH3)) = q11EdgeS005G001082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P00AtanDown ^ 2) 2 3 q11EdgeS005G001082P00AtanH3 q11EdgeS005G001082P00AtanH2 q11EdgeS005G001082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_122cd50b05d6916c : q11EdgeS005G001082P00AtanH1 = N3.frac (37560423839060008463655012729208844531263936078178557683284549812919178798138174985340097509723) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanH1_exact : hsum (-q11EdgeS005G001082P00AtanDown ^ 2) 1 5 = q11EdgeS005G001082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge8 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (-281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P00AtanH1 = N3.frac (37560423839060008463655012729208844531263936078178557683284549812919178798138174985340097509723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_122cd50b05d6916c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P00AtanH2 = N3.frac (298137973368201364504229874197004791117441491015545514710194210680578253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_31ede8a90935108e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-281752111790043258169 : Int) * (298137973368201364504229874197004791117441491015545514710194210680578253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-84001003601294410585863592596463884967199836767944228471325691149787621488287344929085998757 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH2) = N3.frac (-84001003601294410585863592596463884967199836767944228471325691149787621488287344929085998757) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-84001003601294410585863592596463884967199836767944228471325691149787621488287344929085998757 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37560423839060008463655012729208844531263936078178557683284549812919178798138174985340097509723 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH2)) = N3.frac (37560423839060008463655012729208844531263936078178557683284549812919178798138174985340097509723) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37560423839060008463655012729208844531263936078178557683284549812919178798138174985340097509723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37560423839060008463655012729208844531263936078178557683284549812919178798138174985340097509723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH2)) = q11EdgeS005G001082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P00AtanDown ^ 2) 1 4 q11EdgeS005G001082P00AtanH2 q11EdgeS005G001082P00AtanH1 q11EdgeS005G001082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0002caa23da7abfc : q11EdgeS005G001082P00AtanH0 = N3.frac (8522414238170295163140847406702230179081053291824845886722460063418434253317365751935846119980726700739790652074142653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanH0_exact : hsum (-q11EdgeS005G001082P00AtanDown ^ 2) 0 6 = q11EdgeS005G001082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge8 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (-281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P00AtanH0 = N3.frac (8522414238170295163140847406702230179081053291824845886722460063418434253317365751935846119980726700739790652074142653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0002caa23da7abfc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P00AtanH1 = N3.frac (37560423839060008463655012729208844531263936078178557683284549812919178798138174985340097509723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_122cd50b05d6916c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-281752111790043258169 : Int) * (37560423839060008463655012729208844531263936078178557683284549812919178798138174985340097509723 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-10582728736384241268332214985121185581527743935327407305092226938529867822498921098555915842787842722394722076677187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH1) = N3.frac (-10582728736384241268332214985121185581527743935327407305092226938529867822498921098555915842787842722394722076677187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-10582728736384241268332214985121185581527743935327407305092226938529867822498921098555915842787842722394722076677187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8522414238170295163140847406702230179081053291824845886722460063418434253317365751935846119980726700739790652074142653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH1)) = N3.frac (8522414238170295163140847406702230179081053291824845886722460063418434253317365751935846119980726700739790652074142653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8522414238170295163140847406702230179081053291824845886722460063418434253317365751935846119980726700739790652074142653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8522414238170295163140847406702230179081053291824845886722460063418434253317365751935846119980726700739790652074142653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P00AtanDown ^ 2)) * q11EdgeS005G001082P00AtanH1)) = q11EdgeS005G001082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P00AtanDown ^ 2) 0 5 q11EdgeS005G001082P00AtanH1 q11EdgeS005G001082P00AtanH0 q11EdgeS005G001082P00AtanH1_exact hBridge33
theorem q11EdgeS005G001082P00AtanP0_exact : (q11EdgeS005G001082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G001082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b7bb5c3bf7c2eed : q11EdgeS005G001082P00AtanP1 = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanP1_exact : (q11EdgeS005G001082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G001082P00AtanP1 = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1b7bb5c3bf7c2eed
  have hBridge2 : q11EdgeS005G001082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge10 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (281752111790043258169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P00AtanP0 * (q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (281752111790043258169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (281752111790043258169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P00AtanP0 * (q11EdgeS005G001082P00AtanDown ^ 2)) = q11EdgeS005G001082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P00AtanDown ^ 2) 0 q11EdgeS005G001082P00AtanP0 q11EdgeS005G001082P00AtanP1 q11EdgeS005G001082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4bcada54eb02a076 : q11EdgeS005G001082P00AtanP2 = N3.frac (79384252498149033165035839296289185232561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanP2_exact : (q11EdgeS005G001082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G001082P00AtanP2 = N3.frac (79384252498149033165035839296289185232561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4bcada54eb02a076
  have hBridge2 : q11EdgeS005G001082P00AtanP1 = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1b7bb5c3bf7c2eed
  have hBridge3 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge10 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (281752111790043258169 : Int) * (281752111790043258169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (79384252498149033165035839296289185232561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P00AtanP1 * (q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (79384252498149033165035839296289185232561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79384252498149033165035839296289185232561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (79384252498149033165035839296289185232561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P00AtanP1 * (q11EdgeS005G001082P00AtanDown ^ 2)) = q11EdgeS005G001082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P00AtanDown ^ 2) 1 q11EdgeS005G001082P00AtanP1 q11EdgeS005G001082P00AtanP2 q11EdgeS005G001082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_56c2c8ff6d8bb0a2 : q11EdgeS005G001082P00AtanP3 = N3.frac (22366680784227507177806098915828385175039879738641852428040809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanP3_exact : (q11EdgeS005G001082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G001082P00AtanP3 = N3.frac (22366680784227507177806098915828385175039879738641852428040809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_56c2c8ff6d8bb0a2
  have hBridge2 : q11EdgeS005G001082P00AtanP2 = N3.frac (79384252498149033165035839296289185232561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4bcada54eb02a076
  have hBridge3 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge10 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79384252498149033165035839296289185232561 : Int) * (281752111790043258169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (22366680784227507177806098915828385175039879738641852428040809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P00AtanP2 * (q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (22366680784227507177806098915828385175039879738641852428040809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22366680784227507177806098915828385175039879738641852428040809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (22366680784227507177806098915828385175039879738641852428040809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P00AtanP2 * (q11EdgeS005G001082P00AtanDown ^ 2)) = q11EdgeS005G001082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P00AtanDown ^ 2) 2 q11EdgeS005G001082P00AtanP2 q11EdgeS005G001082P00AtanP3 q11EdgeS005G001082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_61fb01aa04e1ee37 : q11EdgeS005G001082P00AtanP4 = N3.frac (6301859544689881012811584554716223229569146534890874157777510793132843359654618721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanP4_exact : (q11EdgeS005G001082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G001082P00AtanP4 = N3.frac (6301859544689881012811584554716223229569146534890874157777510793132843359654618721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_61fb01aa04e1ee37
  have hBridge2 : q11EdgeS005G001082P00AtanP3 = N3.frac (22366680784227507177806098915828385175039879738641852428040809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_56c2c8ff6d8bb0a2
  have hBridge3 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge10 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22366680784227507177806098915828385175039879738641852428040809 : Int) * (281752111790043258169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6301859544689881012811584554716223229569146534890874157777510793132843359654618721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P00AtanP3 * (q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (6301859544689881012811584554716223229569146534890874157777510793132843359654618721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6301859544689881012811584554716223229569146534890874157777510793132843359654618721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6301859544689881012811584554716223229569146534890874157777510793132843359654618721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P00AtanP3 * (q11EdgeS005G001082P00AtanDown ^ 2)) = q11EdgeS005G001082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P00AtanDown ^ 2) 3 q11EdgeS005G001082P00AtanP3 q11EdgeS005G001082P00AtanP4 q11EdgeS005G001082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_75a6468adc5e61c2 : q11EdgeS005G001082P00AtanP5 = N3.frac (1775562234920614462908686451592884793793986712164971139090943392765571318816255974246521287868263581849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanP5_exact : (q11EdgeS005G001082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G001082P00AtanP5 = N3.frac (1775562234920614462908686451592884793793986712164971139090943392765571318816255974246521287868263581849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_75a6468adc5e61c2
  have hBridge2 : q11EdgeS005G001082P00AtanP4 = N3.frac (6301859544689881012811584554716223229569146534890874157777510793132843359654618721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_61fb01aa04e1ee37
  have hBridge3 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge10 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6301859544689881012811584554716223229569146534890874157777510793132843359654618721 : Int) * (281752111790043258169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1775562234920614462908686451592884793793986712164971139090943392765571318816255974246521287868263581849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P00AtanP4 * (q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (1775562234920614462908686451592884793793986712164971139090943392765571318816255974246521287868263581849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1775562234920614462908686451592884793793986712164971139090943392765571318816255974246521287868263581849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1775562234920614462908686451592884793793986712164971139090943392765571318816255974246521287868263581849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P00AtanP4 * (q11EdgeS005G001082P00AtanDown ^ 2)) = q11EdgeS005G001082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P00AtanDown ^ 2) 4 q11EdgeS005G001082P00AtanP4 q11EdgeS005G001082P00AtanP5 q11EdgeS005G001082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4b5a0b32b84c472e : q11EdgeS005G001082P00AtanP6 = N3.frac (500268409303532015500167247313277248179725457685286971731653708452462046017989170186652133398954987171837965895470169374481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanP6_exact : (q11EdgeS005G001082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G001082P00AtanP6 = N3.frac (500268409303532015500167247313277248179725457685286971731653708452462046017989170186652133398954987171837965895470169374481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4b5a0b32b84c472e
  have hBridge2 : q11EdgeS005G001082P00AtanP5 = N3.frac (1775562234920614462908686451592884793793986712164971139090943392765571318816255974246521287868263581849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_75a6468adc5e61c2
  have hBridge3 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16785473237 : Int) * (16785473237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281752111790043258169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P00AtanDown ^ 2) = (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanDown) := pow_two q11EdgeS005G001082P00AtanDown
  have hBridge10 : (q11EdgeS005G001082P00AtanDown ^ 2) = N3.frac (281752111790043258169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1775562234920614462908686451592884793793986712164971139090943392765571318816255974246521287868263581849 : Int) * (281752111790043258169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (500268409303532015500167247313277248179725457685286971731653708452462046017989170186652133398954987171837965895470169374481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P00AtanP5 * (q11EdgeS005G001082P00AtanDown ^ 2)) = N3.frac (500268409303532015500167247313277248179725457685286971731653708452462046017989170186652133398954987171837965895470169374481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (500268409303532015500167247313277248179725457685286971731653708452462046017989170186652133398954987171837965895470169374481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (500268409303532015500167247313277248179725457685286971731653708452462046017989170186652133398954987171837965895470169374481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P00AtanP5 * (q11EdgeS005G001082P00AtanDown ^ 2)) = q11EdgeS005G001082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P00AtanDown ^ 2) 5 q11EdgeS005G001082P00AtanP5 q11EdgeS005G001082P00AtanP6 q11EdgeS005G001082P00AtanP5_exact hBridge19
def q11EdgeS005G001082P00AtanSeries : QI := ⟨((10808760651733162791991852955971661807955548391300416372668707852393408274288289213015348984652130969747457364972453061199248620237245068303940570094911 : Rat) / (3465 * 2 ^ 494)), ((10808760651894351023867572129967518190403148945358645287491284995352646800742484861206941964976030366118481649732097905537728185379442950849597842088641 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS005G001082P00AtanShifted : QI := ⟨((11906835905675627310666473728348474431899126547304016382367905047560216800116483810883978697260871209676603179193543867704781894488325590452059314833704046085648073487 : Rat) / (330448150634765625 * 2 ^ 494)), ((11906835905690999418368055930055979032269417628016147467780221968673544668680356574509831541894438183333639133630988268405992563960547114167568793881852160896427441393 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS005G001082P00AtanPositive : QI := ⟨((14641729649914174758569020551278769667910811244846914324666545314124902796052471075854491702406605097266345652051723303519231702939611840653504036697308272817188553487 : Rat) / (330448150634765625 * 2 ^ 494)), ((14641729649929546866355109461789750151732174469318680732339947333397091016473585861863953242938691507436794580294753639220979874883205817090362947274587121288798354673 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS005G001082P00AtanValue : QI := ⟨((952513251833 : Rat) / 1099511627776), ((952513251835 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_18d9ca2877e3c3fe : q11EdgeS005G001082P00AtanSeries.lo = N3.frac (10808760651733162791991852955971661807955548391300416372668707852393408274288289213015348984652130969747457364972453061199248620237245068303940570094911) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84e54d01ef3dda0f : q11EdgeS005G001082P00AtanSeries.hi = N3.frac (10808760651894351023867572129967518190403148945358645287491284995352646800742484861206941964976030366118481649732097905537728185379442950849597842088641) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanSeries_exact : atser q11EdgeS005G001082P00AtanRatio = q11EdgeS005G001082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082P00AtanRatio q11EdgeS005G001082P00AtanDown q11EdgeS005G001082P00AtanUp q11EdgeS005G001082P00AtanH0 q11EdgeS005G001082P00AtanP6 q11EdgeS005G001082P00AtanSeries
    q11EdgeS005G001082P00AtanDown_exact q11EdgeS005G001082P00AtanUp_exact q11EdgeS005G001082P00AtanH0_exact q11EdgeS005G001082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P00AtanDown = N3.frac (16785473237) (274877906944) := by simp only [q11EdgeS005G001082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P00AtanUp = N3.frac (67141892949) (1099511627776) := by simp only [q11EdgeS005G001082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P00AtanH0 = N3.frac (8522414238170295163140847406702230179081053291824845886722460063418434253317365751935846119980726700739790652074142653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0002caa23da7abfc
  have hBridge7 : q11EdgeS005G001082P00AtanP6 = N3.frac (500268409303532015500167247313277248179725457685286971731653708452462046017989170186652133398954987171837965895470169374481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4b5a0b32b84c472e
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (16785473237 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G001082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16785473237 : Int) * (8522414238170295163140847406702230179081053291824845886722460063418434253317365751935846119980726700739790652074142653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (143052756109435233309291243006701139099178737283696701523229387041311450891502721296459525987886778991079064091373300041651677761 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanH0) = N3.frac (143052756109435233309291243006701139099178737283696701523229387041311450891502721296459525987886778991079064091373300041651677761) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16785473237 : Int) * (500268409303532015500167247313277248179725457685286971731653708452462046017989170186652133398954987171837965895470169374481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8397241995680998455750726498800975404081788635983960432666448868980602360193219636723887679797112780940564496638933267567207856264997 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanP6) = N3.frac (8397241995680998455750726498800975404081788635983960432666448868980602360193219636723887679797112780940564496638933267567207856264997) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (8397241995680998455750726498800975404081788635983960432666448868980602360193219636723887679797112780940564496638933267567207856264997 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (645941691975461419673132807600075031083214510460304648666649912998507873861016895132606744599777906226197268972225635966708296635769 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanP6) / (13 : Rat)) = N3.frac (645941691975461419673132807600075031083214510460304648666649912998507873861016895132606744599777906226197268972225635966708296635769) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((143052756109435233309291243006701139099178737283696701523229387041311450891502721296459525987886778991079064091373300041651677761 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (645941691975461419673132807600075031083214510460304648666649912998507873861016895132606744599777906226197268972225635966708296635769 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (10808760651733162791991852955971661807955548391300416372668707852393408274288289213015348984652130969747457364972453061199248620237245068303940570094911 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanH0) - ((q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanP6) / (13 : Rat))) = N3.frac (10808760651733162791991852955971661807955548391300416372668707852393408274288289213015348984652130969747457364972453061199248620237245068303940570094911) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((143052756109435233309291243006701139099178737283696701523229387041311450891502721296459525987886778991079064091373300041651677761 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (645941691975461419673132807600075031083214510460304648666649912998507873861016895132606744599777906226197268972225635966708296635769 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (10808760651733167268367778345919300142765905059820381779345265342304623534172186292674914841499214238712197441433343208746322597760902317592436255974081 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanH0) + ((q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanP6) / (13 : Rat))) = N3.frac (10808760651733167268367778345919300142765905059820381779345265342304623534172186292674914841499214238712197441433343208746322597760902317592436255974081) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((67141892949 : Int) * 274877906944 - (16785473237 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G001082P00AtanUp - q11EdgeS005G001082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((10808760651733167268367778345919300142765905059820381779345265342304623534172186292674914841499214238712197441433343208746322597760902317592436255974081 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (10808760651894351023867572129967518190403148945358645287491284995352646800742484861206941964976030366118481649732097905537728185379442950849597842088641 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanH0) + ((q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P00AtanUp - q11EdgeS005G001082P00AtanDown)) = N3.frac (10808760651894351023867572129967518190403148945358645287491284995352646800742484861206941964976030366118481649732097905537728185379442950849597842088641) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G001082P00AtanSeries.lo = N3.frac (10808760651733162791991852955971661807955548391300416372668707852393408274288289213015348984652130969747457364972453061199248620237245068303940570094911) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18d9ca2877e3c3fe
  have hBridge52 : q11EdgeS005G001082P00AtanSeries.hi = N3.frac (10808760651894351023867572129967518190403148945358645287491284995352646800742484861206941964976030366118481649732097905537728185379442950849597842088641) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_84e54d01ef3dda0f
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (10808760651733162791991852955971661807955548391300416372668707852393408274288289213015348984652130969747457364972453061199248620237245068303940570094911 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (10808760651733162791991852955971661807955548391300416372668707852393408274288289213015348984652130969747457364972453061199248620237245068303940570094911 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanH0) - ((q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanP6) / (13 : Rat))) = q11EdgeS005G001082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (10808760651894351023867572129967518190403148945358645287491284995352646800742484861206941964976030366118481649732097905537728185379442950849597842088641 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (10808760651894351023867572129967518190403148945358645287491284995352646800742484861206941964976030366118481649732097905537728185379442950849597842088641 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanH0) + ((q11EdgeS005G001082P00AtanDown * q11EdgeS005G001082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P00AtanUp - q11EdgeS005G001082P00AtanDown)) = q11EdgeS005G001082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_315cbce03a851768 : q11EdgeS005G001082P00AtanShifted.lo = N3.frac (11906835905675627310666473728348474431899126547304016382367905047560216800116483810883978697260871209676603179193543867704781894488325590452059314833704046085648073487) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2fa1f3f43c889afd : q11EdgeS005G001082P00AtanShifted.hi = N3.frac (11906835905690999418368055930055979032269417628016147467780221968673544668680356574509831541894438183333639133630988268405992563960547114167568793881852160896427441393) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanShifted_exact : atanS q11EdgeS005G001082P00AtanReduced = q11EdgeS005G001082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082P00AtanReduced q11EdgeS005G001082P00AtanRatio q11EdgeS005G001082P00AtanIndex q11EdgeS005G001082P00AtanSeries q11EdgeS005G001082P00AtanShifted
    q11EdgeS005G001082P00AtanIndex_exact q11EdgeS005G001082P00AtanRatio_exact q11EdgeS005G001082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P00AtanSeries.lo = N3.frac (10808760651733162791991852955971661807955548391300416372668707852393408274288289213015348984652130969747457364972453061199248620237245068303940570094911) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18d9ca2877e3c3fe
  have hBridge9 : q11EdgeS005G001082P00AtanSeries.hi = N3.frac (10808760651894351023867572129967518190403148945358645287491284995352646800742484861206941964976030366118481649732097905537728185379442950849597842088641) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_84e54d01ef3dda0f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (10808760651733162791991852955971661807955548391300416372668707852393408274288289213015348984652130969747457364972453061199248620237245068303940570094911 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (11906835905675627310666473728348474431899126547304016382367905047560216800116483810883978697260871209676603179193543867704781894488325590452059314833704046085648073487 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G001082P00AtanSeries.lo) = N3.frac (11906835905675627310666473728348474431899126547304016382367905047560216800116483810883978697260871209676603179193543867704781894488325590452059314833704046085648073487) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (10808760651894351023867572129967518190403148945358645287491284995352646800742484861206941964976030366118481649732097905537728185379442950849597842088641 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (11906835905690999418368055930055979032269417628016147467780221968673544668680356574509831541894438183333639133630988268405992563960547114167568793881852160896427441393 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G001082P00AtanSeries.hi) = N3.frac (11906835905690999418368055930055979032269417628016147467780221968673544668680356574509831541894438183333639133630988268405992563960547114167568793881852160896427441393) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082P00AtanShifted.lo = N3.frac (11906835905675627310666473728348474431899126547304016382367905047560216800116483810883978697260871209676603179193543867704781894488325590452059314833704046085648073487) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_315cbce03a851768
  have hBridge21 : q11EdgeS005G001082P00AtanShifted.hi = N3.frac (11906835905690999418368055930055979032269417628016147467780221968673544668680356574509831541894438183333639133630988268405992563960547114167568793881852160896427441393) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2fa1f3f43c889afd
  have hInt22 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (11906835905675627310666473728348474431899126547304016382367905047560216800116483810883978697260871209676603179193543867704781894488325590452059314833704046085648073487 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (11906835905675627310666473728348474431899126547304016382367905047560216800116483810883978697260871209676603179193543867704781894488325590452059314833704046085648073487 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G001082P00AtanSeries.lo) = q11EdgeS005G001082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (11906835905690999418368055930055979032269417628016147467780221968673544668680356574509831541894438183333639133630988268405992563960547114167568793881852160896427441393 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (11906835905690999418368055930055979032269417628016147467780221968673544668680356574509831541894438183333639133630988268405992563960547114167568793881852160896427441393 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G001082P00AtanSeries.hi) = q11EdgeS005G001082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_63c4df3b93716ffa : q11EdgeS005G001082P00AtanPositive.lo = N3.frac (14641729649914174758569020551278769667910811244846914324666545314124902796052471075854491702406605097266345652051723303519231702939611840653504036697308272817188553487) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa851b24574ea8ce : q11EdgeS005G001082P00AtanPositive.hi = N3.frac (14641729649929546866355109461789750151732174469318680732339947333397091016473585861863953242938691507436794580294753639220979874883205817090362947274587121288798354673) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G001082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P00AtanPositive_exact : atanP q11EdgeS005G001082P00AtanMagnitude = q11EdgeS005G001082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082P00AtanMagnitude q11EdgeS005G001082P00AtanReduced q11EdgeS005G001082P00AtanShifted q11EdgeS005G001082P00AtanPositive
    q11EdgeS005G001082P00AtanReduced_exact q11EdgeS005G001082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P00AtanMagnitude = N3.frac (9736600040965146623991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8276051446850000000000 < (9736600040965146623991 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G001082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G001082P00AtanShifted.lo = N3.frac (11906835905675627310666473728348474431899126547304016382367905047560216800116483810883978697260871209676603179193543867704781894488325590452059314833704046085648073487) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_315cbce03a851768
  have hBridge24 : q11EdgeS005G001082P00AtanShifted.hi = N3.frac (11906835905690999418368055930055979032269417628016147467780221968673544668680356574509831541894438183333639133630988268405992563960547114167568793881852160896427441393) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2fa1f3f43c889afd
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (11906835905690999418368055930055979032269417628016147467780221968673544668680356574509831541894438183333639133630988268405992563960547114167568793881852160896427441393 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (14641729649914174758569020551278769667910811244846914324666545314124902796052471075854491702406605097266345652051723303519231702939611840653504036697308272817188553487 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082P00AtanShifted.hi) = N3.frac (14641729649914174758569020551278769667910811244846914324666545314124902796052471075854491702406605097266345652051723303519231702939611840653504036697308272817188553487) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (11906835905675627310666473728348474431899126547304016382367905047560216800116483810883978697260871209676603179193543867704781894488325590452059314833704046085648073487 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (14641729649929546866355109461789750151732174469318680732339947333397091016473585861863953242938691507436794580294753639220979874883205817090362947274587121288798354673 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082P00AtanShifted.lo) = N3.frac (14641729649929546866355109461789750151732174469318680732339947333397091016473585861863953242938691507436794580294753639220979874883205817090362947274587121288798354673) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G001082P00AtanPositive.lo = N3.frac (14641729649914174758569020551278769667910811244846914324666545314124902796052471075854491702406605097266345652051723303519231702939611840653504036697308272817188553487) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63c4df3b93716ffa
  have hBridge46 : q11EdgeS005G001082P00AtanPositive.hi = N3.frac (14641729649929546866355109461789750151732174469318680732339947333397091016473585861863953242938691507436794580294753639220979874883205817090362947274587121288798354673) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa851b24574ea8ce
  have hInt47 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (14641729649914174758569020551278769667910811244846914324666545314124902796052471075854491702406605097266345652051723303519231702939611840653504036697308272817188553487 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (14641729649914174758569020551278769667910811244846914324666545314124902796052471075854491702406605097266345652051723303519231702939611840653504036697308272817188553487 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G001082P00AtanShifted.hi) = q11EdgeS005G001082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (14641729649929546866355109461789750151732174469318680732339947333397091016473585861863953242938691507436794580294753639220979874883205817090362947274587121288798354673 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (14641729649929546866355109461789750151732174469318680732339947333397091016473585861863953242938691507436794580294753639220979874883205817090362947274587121288798354673 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G001082P00AtanShifted.lo) = q11EdgeS005G001082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G001082P00AtanValue_exact : atanI q11EdgeS005G001082P00AtanArgument = q11EdgeS005G001082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082P00AtanArgument q11EdgeS005G001082P00AtanMagnitude q11EdgeS005G001082P00AtanPositive q11EdgeS005G001082P00AtanValue
    q11EdgeS005G001082P00AtanMagnitude_exact q11EdgeS005G001082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P00AtanArgument = N3.frac (9736600040965146623991) (8276051446850000000000) := by simp only [q11EdgeS005G001082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8276051446850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8276051446850000000000 ≤ (9736600040965146623991 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P00AtanPositive.lo = N3.frac (14641729649914174758569020551278769667910811244846914324666545314124902796052471075854491702406605097266345652051723303519231702939611840653504036697308272817188553487) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63c4df3b93716ffa
  have hBridge10 : q11EdgeS005G001082P00AtanPositive.hi = N3.frac (14641729649929546866355109461789750151732174469318680732339947333397091016473585861863953242938691507436794580294753639220979874883205817090362947274587121288798354673) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa851b24574ea8ce
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (952513251833 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) ≤ (14641729649914174758569020551278769667910811244846914324666545314124902796052471075854491702406605097266345652051723303519231702939611840653504036697308272817188553487 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12612451615307990227977089292178809323500667269693040442238580722394571010772661672270129651389099335400617176463109080378541734812054438615417594898079716406210854912 rfl
  have hInt13 : (14641729649914174758569020551278769667910811244846914324666545314124902796052471075854491702406605097266345652051723303519231702939611840653504036697308272817188553487 : Int) * 1099511627776 < ((952513251833 : Int)+1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4288890145387186462237339459748255128716352362079029929209823754327168168931225630412465109728087664706883317811381463891344571014092293550669061101920283593789145087 rfl
  have hBridge14 : (rdn q11EdgeS005G001082P00AtanPositive.lo) = N3.frac (952513251833) 1099511627776 := root129_rdn_cert (952513251833 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((952513251835 : Int)-1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) < (14641729649929546866355109461789750151732174469318680732339947333397091016473585861863953242938691507436794580294753639220979874883205817090362947274587121288798354673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12612921108843555142353208228446856613579608292939241260399169286345434396873744137290464894270615040462020816565478318642002116705236959723221462572621941540806197247 rfl
  have hInt17 : (14641729649929546866355109461789750151732174469318680732339947333397091016473585861863953242938691507436794580294753639220979874883205817090362947274587121288798354673 : Int) * 1099511627776 ≤ (952513251835 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4288420651851621547861220523480207838637411338832829111049235190376304782830143165392129866846571959645479677709012225627884189120909772442865193427378058459193802752 rfl
  have hBridge18 : (rup q11EdgeS005G001082P00AtanPositive.hi) = N3.frac (952513251835) 1099511627776 := root129_rup_cert (952513251835 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082P00AtanValue.lo = N3.frac (952513251833) (1099511627776) := by simp only [q11EdgeS005G001082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082P00AtanValue.hi = N3.frac (952513251835) (1099511627776) := by simp only [q11EdgeS005G001082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (952513251833 : Int) * 1099511627776 = (952513251833 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082P00AtanPositive.lo) = q11EdgeS005G001082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (952513251835 : Int) * 1099511627776 = (952513251835 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082P00AtanPositive.hi) = q11EdgeS005G001082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082P00 : EV := ⟨⟨((357751439559 : Rat) / 1099511627776), ((178875719967 : Rat) / 549755813888)⟩, ⟨((142393893945 : Rat) / 274877906944), ((1139151152141 : Rat) / 2199023255552)⟩, ⟨((952513251833 : Rat) / 1099511627776), ((952513251835 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G001082P00AtU_exact : edge q11EdgeS005G001082P00U q11EdgeS005G001082Y = q11EdgeS005G001082P00 := by
  refine q11Edge082_exact q11EdgeS005G001082P00U q11EdgeS005G001082Y q11EdgeS005G001082P00LogArgument q11EdgeS005G001082P00AtanArgument q11EdgeS005G001082P00LogValue q11EdgeS005G001082P00AtanValue q11EdgeS005G001082P00
    q11EdgeS005G001082P00LogArgument_exact q11EdgeS005G001082P00AtanArgument_exact q11EdgeS005G001082P00LogValue_exact q11EdgeS005G001082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P00U = N3.frac (9736600040965146623991) (7612193800686790045000) := by simp only [q11EdgeS005G001082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 7612193800686790045000 ≤ (9736600040965146623991 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082P00LogValue.lo = N3.frac (142393893945) (137438953472) := by simp only [q11EdgeS005G001082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082P00LogValue.hi = N3.frac (1139151152141) (1099511627776) := by simp only [q11EdgeS005G001082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (142393893945 : Int) * (274877906944 : Int) = (142393893945 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.lo) = N3.frac (142393893945) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1139151152141 : Int) * (2199023255552 : Int) = (1139151152141 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.hi) = N3.frac (1139151152141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082P00AtanValue.lo = N3.frac (952513251833) (1099511627776) := by simp only [q11EdgeS005G001082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082P00AtanValue.hi = N3.frac (952513251835) (1099511627776) := by simp only [q11EdgeS005G001082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((142393893945 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-132484012999 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.lo) - (1 : Rat)) = N3.frac (-132484012999) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2092423899184877157279575572480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9736600040965146623991 : Int) * (-132484012999 : Int) * (2092423899184877157279575572480000 : Int) = (-1289943846393290417838764609259009 : Int) * 7612193800686790045000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1289943846393290417838764609259009) (2092423899184877157279575572480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (952513251833 : Int) * (13077649369905482232997347328 : Int) = (12317263556212965725900078125 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082P00AtanValue.lo) = N3.frac (12317263556212965725900078125) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2092423899184877157279575572480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2092423899184877157279575572480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1289943846393290417838764609259009 : Int) * 13077649369905482232997347328 + (12317263556212965725900078125 : Int) * 2092423899184877157279575572480000) * (2092423899184877157279575572480000 : Int) = (680818322600784098305247890740991 : Int) * 2092423899184877157279575572480000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P00AtanValue.lo)) = N3.frac (680818322600784098305247890740991) (2092423899184877157279575572480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1139151152141 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1059872103411 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1059872103411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (9736600040965146623991 : Int) * (-1059872103411 : Int) * (16739391193479017258236604579840000 : Int) = (-10319550765489358718909366685533301 : Int) * 7612193800686790045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.hi) - (1 : Rat))) = N3.frac (-10319550765489358718909366685533301) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (952513251835 : Int) * (13077649369905482232997347328 : Int) = (12317263556238828386671484375 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082P00AtanValue.hi) = N3.frac (12317263556238828386671484375) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (16739391193479017258236604579840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-10319550765489358718909366685533301 : Int) * 13077649369905482232997347328 + (12317263556238828386671484375 : Int) * 16739391193479017258236604579840000) * (16739391193479017258236604579840000 : Int) = (5446546586496341616030133314466699 : Int) * 16739391193479017258236604579840000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P00AtanValue.hi)) = N3.frac (5446546586496341616030133314466699) (16739391193479017258236604579840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2092423899184877157279575572480000 : Nat) := by decide +kernel
  have hInt79 : (357751439559 : Int) * 2092423899184877157279575572480000 ≤ (680818322600784098305247890740991 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (680818322600784098305247890740991 : Int) * 1099511627776 < ((357751439559 : Int)+1) * 2092423899184877157279575572480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P00AtanValue.lo))) = N3.frac (357751439559) 1099511627776 := root129_rdn_cert (357751439559 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (16739391193479017258236604579840000 : Nat) := by decide +kernel
  have hInt83 : ((357751439934 : Int)-1) * 16739391193479017258236604579840000 < (5446546586496341616030133314466699 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5446546586496341616030133314466699 : Int) * 1099511627776 ≤ (357751439934 : Int) * 16739391193479017258236604579840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P00AtanValue.hi))) = N3.frac (357751439934) 1099511627776 := root129_rup_cert (357751439934 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082P00.g.lo = N3.frac (357751439559) (1099511627776) := by simp only [q11EdgeS005G001082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (357751439559 : Int) * 1099511627776 = (357751439559 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P00AtanValue.lo))) = q11EdgeS005G001082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082P00.g.hi = N3.frac (178875719967) (549755813888) := by simp only [q11EdgeS005G001082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (357751439934 : Int) * 549755813888 = (178875719967 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P00AtanValue.hi))) = q11EdgeS005G001082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082P00.l.lo = N3.frac (142393893945) (274877906944) := by simp only [q11EdgeS005G001082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (142393893945 : Int) * 274877906944 = (142393893945 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.lo) = q11EdgeS005G001082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082P00.l.hi = N3.frac (1139151152141) (2199023255552) := by simp only [q11EdgeS005G001082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1139151152141 : Int) * 2199023255552 = (1139151152141 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P00LogValue.hi) = q11EdgeS005G001082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082P00.a.lo = N3.frac (952513251833) (1099511627776) := by simp only [q11EdgeS005G001082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (952513251833 : Int) * 1099511627776 = (952513251833 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082P00AtanValue.lo = q11EdgeS005G001082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082P00.a.hi = N3.frac (952513251835) (1099511627776) := by simp only [q11EdgeS005G001082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (952513251835 : Int) * 1099511627776 = (952513251835 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082P00AtanValue.hi = q11EdgeS005G001082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082P00_exact : edge (q11EdgeS005G001082X - pinnedEdge 0) q11EdgeS005G001082Y = q11EdgeS005G001082P00 := by
  rw [q11EdgeS005G001082P00U_exact]
  exact q11EdgeS005G001082P00AtU_exact

end Li2Lean.P0.Q11Data
end
