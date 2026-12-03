/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G016.Coordinates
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

def q11EdgeS005G016082F03U : Rat := ((691050021716686517229 : Rat) / 168135417552297605000)
def q11EdgeS005G016082F03LogArgument : Rat := ((508525829673933100595699187595833713838441 : Rat) / 28269518635485465554585214488736025000000)
def q11EdgeS005G016082F03AtanArgument : Rat := ((230350007238895505743 : Rat) / 58666379885000000000)
theorem q11EdgeS005G016082F03U_exact : q11EdgeS005G016082X + frequencyEdge 3 = q11EdgeS005G016082F03U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 2 + (7 : Int) * 168135417552297605000) * (168135417552297605000 : Int) = (691050021716686517229 : Int) * 168135417552297605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X + frequencyEdge 3) = N3.frac (691050021716686517229) (168135417552297605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082F03U = N3.frac (691050021716686517229) (168135417552297605000) := by simp only [q11EdgeS005G016082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (691050021716686517229 : Int) * 168135417552297605000 = (691050021716686517229 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X + frequencyEdge 3) = q11EdgeS005G016082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082F03LogArgument_exact : q11EdgeS005G016082F03U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082F03LogArgument := by
  have hBridge1 : q11EdgeS005G016082F03U = N3.frac (691050021716686517229) (168135417552297605000) := by simp only [q11EdgeS005G016082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (691050021716686517229 : Int) * (691050021716686517229 : Int) * (28269518635485465554585214488736025000000 : Int) = (477550132514632907076674187595833713838441 : Int) * 168135417552297605000 * 168135417552297605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F03U * q11EdgeS005G016082F03U) = N3.frac (477550132514632907076674187595833713838441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03U ^ 2) = (q11EdgeS005G016082F03U * q11EdgeS005G016082F03U) := pow_two q11EdgeS005G016082F03U
  have hBridge8 : (q11EdgeS005G016082F03U ^ 2) = N3.frac (477550132514632907076674187595833713838441) (28269518635485465554585214488736025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35199827931000000 : Int) * (35199827931000000 : Int) * (1130780745419418622183408579549441 : Int) = (1239027886372007740761000000000000 : Int) * 33627083510459521 * 33627083510459521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G016082Y * q11EdgeS005G016082Y) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G016082Y ^ 2) = (q11EdgeS005G016082Y * q11EdgeS005G016082Y) := pow_two q11EdgeS005G016082Y
  have hBridge16 : (q11EdgeS005G016082Y ^ 2) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := hBridge15.trans hBridge14
  have hInt17 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((477550132514632907076674187595833713838441 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 28269518635485465554585214488736025000000) * (28269518635485465554585214488736025000000 : Int) = (508525829673933100595699187595833713838441 : Int) * 28269518635485465554585214488736025000000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082F03U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (508525829673933100595699187595833713838441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082F03LogArgument = N3.frac (508525829673933100595699187595833713838441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (508525829673933100595699187595833713838441 : Int) * 28269518635485465554585214488736025000000 = (508525829673933100595699187595833713838441 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082F03U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082F03AtanArgument_exact : q11EdgeS005G016082F03U / q11EdgeS005G016082Y = q11EdgeS005G016082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G016082F03U = N3.frac (691050021716686517229) (168135417552297605000) := by simp only [q11EdgeS005G016082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (691050021716686517229 : Int) * 33627083510459521 * (58666379885000000000 : Int) = (230350007238895505743 : Int) * 168135417552297605000 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F03U / q11EdgeS005G016082Y) = N3.frac (230350007238895505743) (58666379885000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082F03AtanArgument = N3.frac (230350007238895505743) (58666379885000000000) := by simp only [q11EdgeS005G016082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (230350007238895505743 : Int) * 58666379885000000000 = (230350007238895505743 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082F03U / q11EdgeS005G016082Y) = q11EdgeS005G016082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082F03LogK : Int := 4
def q11EdgeS005G016082F03LogDown : Rat := ((618079659801 : Rat) / 549755813888)
def q11EdgeS005G016082F03LogUp : Rat := ((1236159319603 : Rat) / 1099511627776)
def q11EdgeS005G016082F03LogY : Rat := ((68323845913 : Rat) / 1167835473689)
theorem q11EdgeS005G016082F03LogK_exact : logRed q11EdgeS005G016082F03LogArgument = q11EdgeS005G016082F03LogK := by
  have hBridge1 : q11EdgeS005G016082F03LogArgument = N3.frac (508525829673933100595699187595833713838441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28269518635485465554585214488736025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-8364720502369734720325641262952125228839 : Int) * 508525829673933100595699187595833713838441 + (150468654535867391083370805848745059495608 : Int) * 28269518635485465554585214488736025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082F03LogArgument.num = (508525829673933100595699187595833713838441 : Int) ∧ q11EdgeS005G016082F03LogArgument.den = (28269518635485465554585214488736025000000 : Nat) := N3.canonical hInt2 (-8364720502369734720325641262952125228839) (150468654535867391083370805848745059495608) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 508525829673933100595699187595833713838441 := by decide +kernel
  have hInt6 : (508525829673933100595699187595833713838441 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 508525829673933100595699187595833713838441 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28269518635485465554585214488736025000000 := by decide +kernel
  have hInt9 : (28269518635485465554585214488736025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28269518635485465554585214488736025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (452312298167767448873363431819776400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (508525829673933100595699187595833713838441 : Int) * 1 * (452312298167767448873363431819776400000000 : Int) = (508525829673933100595699187595833713838441 : Int) * 28269518635485465554585214488736025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F03LogArgument / pow2z (4 : Int)) = N3.frac (508525829673933100595699187595833713838441) (452312298167767448873363431819776400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (452312298167767448873363431819776400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (508525829673933100595699187595833713838441 : Int) * 3 ≤ (4 : Int) * 452312298167767448873363431819776400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G016082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (452312298167767448873363431819776400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 452312298167767448873363431819776400000000 ≤ (508525829673933100595699187595833713838441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G016082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 508525829673933100595699187595833713838441 : Int) - (Nat.log2 28269518635485465554585214488736025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G016082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G016082F03LogDown_exact : rdn (q11EdgeS005G016082F03LogArgument / pow2z q11EdgeS005G016082F03LogK) = q11EdgeS005G016082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G016082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G016082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F03LogArgument = N3.frac (508525829673933100595699187595833713838441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (452312298167767448873363431819776400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (508525829673933100595699187595833713838441 : Int) * 1 * (452312298167767448873363431819776400000000 : Int) = (508525829673933100595699187595833713838441 : Int) * 28269518635485465554585214488736025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F03LogArgument / pow2z q11EdgeS005G016082F03LogK) = N3.frac (508525829673933100595699187595833713838441) (452312298167767448873363431819776400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (452312298167767448873363431819776400000000 : Nat) := by decide +kernel
  have hInt17 : (1236159319602 : Int) * 452312298167767448873363431819776400000000 ≤ (508525829673933100595699187595833713838441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (508525829673933100595699187595833713838441 : Int) * 1099511627776 < ((1236159319602 : Int)+1) * 452312298167767448873363431819776400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082F03LogArgument / pow2z q11EdgeS005G016082F03LogK)) = N3.frac (1236159319602) 1099511627776 := root129_rdn_cert (1236159319602 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082F03LogDown = N3.frac (618079659801) (549755813888) := by simp only [q11EdgeS005G016082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1236159319602 : Int) * 549755813888 = (618079659801 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082F03LogArgument / pow2z q11EdgeS005G016082F03LogK)) = q11EdgeS005G016082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082F03LogUp_exact : rup (q11EdgeS005G016082F03LogArgument / pow2z q11EdgeS005G016082F03LogK) = q11EdgeS005G016082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G016082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G016082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F03LogArgument = N3.frac (508525829673933100595699187595833713838441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (452312298167767448873363431819776400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (508525829673933100595699187595833713838441 : Int) * 1 * (452312298167767448873363431819776400000000 : Int) = (508525829673933100595699187595833713838441 : Int) * 28269518635485465554585214488736025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F03LogArgument / pow2z q11EdgeS005G016082F03LogK) = N3.frac (508525829673933100595699187595833713838441) (452312298167767448873363431819776400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (452312298167767448873363431819776400000000 : Nat) := by decide +kernel
  have hInt17 : ((1236159319603 : Int)-1) * 452312298167767448873363431819776400000000 < (508525829673933100595699187595833713838441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (508525829673933100595699187595833713838441 : Int) * 1099511627776 ≤ (1236159319603 : Int) * 452312298167767448873363431819776400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082F03LogArgument / pow2z q11EdgeS005G016082F03LogK)) = N3.frac (1236159319603) 1099511627776 := root129_rup_cert (1236159319603 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082F03LogUp = N3.frac (1236159319603) (1099511627776) := by simp only [q11EdgeS005G016082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1236159319603 : Int) * 1099511627776 = (1236159319603 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082F03LogArgument / pow2z q11EdgeS005G016082F03LogK)) = q11EdgeS005G016082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082F03LogY_exact : logCoordinate q11EdgeS005G016082F03LogDown = q11EdgeS005G016082F03LogY := by
  have hBridge1 : q11EdgeS005G016082F03LogDown = N3.frac (618079659801) (549755813888) := by simp only [q11EdgeS005G016082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((618079659801 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (68323845913 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082F03LogDown - (1 : Rat)) = N3.frac (68323845913) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((618079659801 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1167835473689 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082F03LogDown + (1 : Rat)) = N3.frac (1167835473689) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68323845913 : Int) * 549755813888 * (1167835473689 : Int) = (68323845913 : Int) * 549755813888 * (1167835473689 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082F03LogDown - (1 : Rat)) / (q11EdgeS005G016082F03LogDown + (1 : Rat))) = N3.frac (68323845913) (1167835473689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082F03LogDown = ((q11EdgeS005G016082F03LogDown - (1 : Rat)) / (q11EdgeS005G016082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082F03LogDown = N3.frac (68323845913) (1167835473689) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68323845913 : Int) * 1167835473689 = (68323845913 : Int) * 1167835473689 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082F03LogDown = q11EdgeS005G016082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082F03LogH0 : Rat := ((16368772278528164324238201893663882174014823865558002919393298791242636351559024662685977745216439236805074564862223367695788 : Rat) / 16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465)
def q11EdgeS005G016082F03LogH1 : Rat := ((4004317060575834174212802109358792264637508420696823395683640506848681933297209890484863828039256867 : Rat) / 11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665)
def q11EdgeS005G016082F03LogH2 : Rat := ((1762327151147208656011765509456544945459170133242773515333610962356788254048 : Rat) / 8790087886758930810104886412295972592272437938228937757082755773223173835865)
def q11EdgeS005G016082F03LogH3 : Rat := ((184637413764964937009520149740620266676891012911375 : Rat) / 1289020685930505341524444936961168395278728572257813)
def q11EdgeS005G016082F03LogH4 : Rat := ((15044249960953611425188052 : Rat) / 135020129667034690115603379)
def q11EdgeS005G016082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082F03LogP1 : Rat := ((4668147920343366803569 : Rat) / 1363839693606411011268721)
def q11EdgeS005G016082F03LogP2 : Rat := ((21791605006206100459873252614753192231137761 : Rat) / 1860058709856429064248838292873258867646072975841)
def q11EdgeS005G016082F03LogP3 : Rat := ((101726435590665108708687574779729455324352973233851896426665469009 : Rat) / 2536821900940528372324642543231160921290746879719751156445239761391969361)
def q11EdgeS005G016082F03LogP4 : Rat := ((474874048746506779662268225009876472768293619676741872434602980511760786390888560093121 : Rat) / 3459818404112763360927015161673336368520639158020927377448791255201765006325870354406045369657281)
def q11EdgeS005G016082F03LogP5 : Rat := ((2216782303081040214962273241149167653588203050553238897141357059291946227936074439785495003123183930755148849 : Rat) / 4718637672198973096792501802578003483643248173676730070501948594014301570875896043470508045632650118886820412500765207601)
def q11EdgeS005G016082F03LogP6 : Rat := ((10348267697981736924529751668121285802568421824515226161828520459482482001695620975721260317454672351364901467011204572669939442081 : Rat) / 6435465357091515945853607845828653004548765486478269983048552688068019197674395093212589755188855922252182538865055316517040442375565421962748321)
theorem q11EdgeS005G016082F03LogH6_exact : hsum (q11EdgeS005G016082F03LogY ^ 2) 6 0 = q11EdgeS005G016082F03LogH6 := by
  have hBridge1 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge8 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082F03LogH5_exact : hsum (q11EdgeS005G016082F03LogY ^ 2) 5 1 = q11EdgeS005G016082F03LogH5 := by
  have hBridge1 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge8 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4668147920343366803569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1363839693606411011268721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH6)) = q11EdgeS005G016082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F03LogY ^ 2) 5 0 q11EdgeS005G016082F03LogH6 q11EdgeS005G016082F03LogH5 q11EdgeS005G016082F03LogH6_exact hBridge32
theorem q11EdgeS005G016082F03LogH4_exact : hsum (q11EdgeS005G016082F03LogY ^ 2) 4 2 = q11EdgeS005G016082F03LogH4 := by
  have hBridge1 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge8 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F03LogH4 = N3.frac (15044249960953611425188052) (135020129667034690115603379) := by simp only [q11EdgeS005G016082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15002236629670521123955931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4668147920343366803569 : Int) * (1 : Int) * (15002236629670521123955931 : Int) = (4668147920343366803569 : Int) * 1363839693606411011268721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH5) = N3.frac (4668147920343366803569) (15002236629670521123955931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15002236629670521123955931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (135020129667034690115603379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15002236629670521123955931 + (4668147920343366803569 : Int) * 9) * (135020129667034690115603379 : Int) = (15044249960953611425188052 : Int) * 9 * 15002236629670521123955931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH5)) = N3.frac (15044249960953611425188052) (135020129667034690115603379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135020129667034690115603379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (135020129667034690115603379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15044249960953611425188052 : Int) * 135020129667034690115603379 = (15044249960953611425188052 : Int) * 135020129667034690115603379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH5)) = q11EdgeS005G016082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F03LogY ^ 2) 4 1 q11EdgeS005G016082F03LogH5 q11EdgeS005G016082F03LogH4 q11EdgeS005G016082F03LogH5_exact hBridge32
theorem q11EdgeS005G016082F03LogH3_exact : hsum (q11EdgeS005G016082F03LogY ^ 2) 3 3 = q11EdgeS005G016082F03LogH3 := by
  have hBridge1 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge8 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F03LogH3 = N3.frac (184637413764964937009520149740620266676891012911375) (1289020685930505341524444936961168395278728572257813) := by simp only [q11EdgeS005G016082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F03LogH4 = N3.frac (15044249960953611425188052) (135020129667034690115603379) := by simp only [q11EdgeS005G016082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (135020129667034690115603379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (184145812275786477360634990994452627896961224608259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4668147920343366803569 : Int) * (15044249960953611425188052 : Int) * (184145812275786477360634990994452627896961224608259 : Int) = (70228784168351378412165535166805539989969757588 : Int) * 1363839693606411011268721 * 135020129667034690115603379 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH4) = N3.frac (70228784168351378412165535166805539989969757588) (184145812275786477360634990994452627896961224608259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (184145812275786477360634990994452627896961224608259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1289020685930505341524444936961168395278728572257813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 184145812275786477360634990994452627896961224608259 + (70228784168351378412165535166805539989969757588 : Int) * 7) * (1289020685930505341524444936961168395278728572257813 : Int) = (184637413764964937009520149740620266676891012911375 : Int) * 7 * 184145812275786477360634990994452627896961224608259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH4)) = N3.frac (184637413764964937009520149740620266676891012911375) (1289020685930505341524444936961168395278728572257813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1289020685930505341524444936961168395278728572257813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1289020685930505341524444936961168395278728572257813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (184637413764964937009520149740620266676891012911375 : Int) * 1289020685930505341524444936961168395278728572257813 = (184637413764964937009520149740620266676891012911375 : Int) * 1289020685930505341524444936961168395278728572257813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH4)) = q11EdgeS005G016082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F03LogY ^ 2) 3 2 q11EdgeS005G016082F03LogH4 q11EdgeS005G016082F03LogH3 q11EdgeS005G016082F03LogH4_exact hBridge32
theorem q11EdgeS005G016082F03LogH2_exact : hsum (q11EdgeS005G016082F03LogY ^ 2) 2 4 = q11EdgeS005G016082F03LogH2 := by
  have hBridge1 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge8 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F03LogH2 = N3.frac (1762327151147208656011765509456544945459170133242773515333610962356788254048) (8790087886758930810104886412295972592272437938228937757082755773223173835865) := by simp only [q11EdgeS005G016082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F03LogH3 = N3.frac (184637413764964937009520149740620266676891012911375) (1289020685930505341524444936961168395278728572257813) := by simp only [q11EdgeS005G016082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1289020685930505341524444936961168395278728572257813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1758017577351786162020977282459194518454487587645787551416551154644634767173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4668147920343366803569 : Int) * (184637413764964937009520149740620266676891012911375 : Int) * (1758017577351786162020977282459194518454487587645787551416551154644634767173 : Int) = (861914759084498798157645399470085400936509119397192783411961542430697375 : Int) * 1363839693606411011268721 * 1289020685930505341524444936961168395278728572257813 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH3) = N3.frac (861914759084498798157645399470085400936509119397192783411961542430697375) (1758017577351786162020977282459194518454487587645787551416551154644634767173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1758017577351786162020977282459194518454487587645787551416551154644634767173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8790087886758930810104886412295972592272437938228937757082755773223173835865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1758017577351786162020977282459194518454487587645787551416551154644634767173 + (861914759084498798157645399470085400936509119397192783411961542430697375 : Int) * 5) * (8790087886758930810104886412295972592272437938228937757082755773223173835865 : Int) = (1762327151147208656011765509456544945459170133242773515333610962356788254048 : Int) * 5 * 1758017577351786162020977282459194518454487587645787551416551154644634767173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH3)) = N3.frac (1762327151147208656011765509456544945459170133242773515333610962356788254048) (8790087886758930810104886412295972592272437938228937757082755773223173835865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8790087886758930810104886412295972592272437938228937757082755773223173835865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8790087886758930810104886412295972592272437938228937757082755773223173835865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1762327151147208656011765509456544945459170133242773515333610962356788254048 : Int) * 8790087886758930810104886412295972592272437938228937757082755773223173835865 = (1762327151147208656011765509456544945459170133242773515333610962356788254048 : Int) * 8790087886758930810104886412295972592272437938228937757082755773223173835865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH3)) = q11EdgeS005G016082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F03LogY ^ 2) 2 3 q11EdgeS005G016082F03LogH3 q11EdgeS005G016082F03LogH2 q11EdgeS005G016082F03LogH3_exact hBridge32
theorem q11EdgeS005G016082F03LogH1_exact : hsum (q11EdgeS005G016082F03LogY ^ 2) 1 5 = q11EdgeS005G016082F03LogH1 := by
  have hBridge1 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge8 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F03LogH1 = N3.frac (4004317060575834174212802109358792264637508420696823395683640506848681933297209890484863828039256867) (11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665) := by simp only [q11EdgeS005G016082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F03LogH2 = N3.frac (1762327151147208656011765509456544945459170133242773515333610962356788254048) (8790087886758930810104886412295972592272437938228937757082755773223173835865) := by simp only [q11EdgeS005G016082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8790087886758930810104886412295972592272437938228937757082755773223173835865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4668147920343366803569 : Int) * (1762327151147208656011765509456544945459170133242773515333610962356788254048 : Int) * (11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 : Int) = (8226803825592492342099597626088758996170193182652274730286607090643350990829631145881426085097312 : Int) * 1363839693606411011268721 * 8790087886758930810104886412295972592272437938228937757082755773223173835865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH2) = N3.frac (8226803825592492342099597626088758996170193182652274730286607090643350990829631145881426085097312) (11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 + (8226803825592492342099597626088758996170193182652274730286607090643350990829631145881426085097312 : Int) * 3) * (11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 : Int) = (4004317060575834174212802109358792264637508420696823395683640506848681933297209890484863828039256867 : Int) * 3 * 11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH2)) = N3.frac (4004317060575834174212802109358792264637508420696823395683640506848681933297209890484863828039256867) (11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4004317060575834174212802109358792264637508420696823395683640506848681933297209890484863828039256867 : Int) * 11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 = (4004317060575834174212802109358792264637508420696823395683640506848681933297209890484863828039256867 : Int) * 11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH2)) = q11EdgeS005G016082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F03LogY ^ 2) 1 4 q11EdgeS005G016082F03LogH2 q11EdgeS005G016082F03LogH1 q11EdgeS005G016082F03LogH2_exact hBridge32
theorem q11EdgeS005G016082F03LogH0_exact : hsum (q11EdgeS005G016082F03LogY ^ 2) 0 6 = q11EdgeS005G016082F03LogH0 := by
  have hBridge1 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge8 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F03LogH0 = N3.frac (16368772278528164324238201893663882174014823865558002919393298791242636351559024662685977745216439236805074564862223367695788) (16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465) := by simp only [q11EdgeS005G016082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F03LogH1 = N3.frac (4004317060575834174212802109358792264637508420696823395683640506848681933297209890484863828039256867) (11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665) := by simp only [q11EdgeS005G016082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4668147920343366803569 : Int) * (4004317060575834174212802109358792264637508420696823395683640506848681933297209890484863828039256867 : Int) * (16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 : Int) = (18692744358722543852183147731100103190968943768133225104046912983081408474044872060667367099306574862241835547071923358323 : Int) * 1363839693606411011268721 * 11988270770250725045612107535198110516924014682542513362860061699274115746919140778016947205862478665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH1) = N3.frac (18692744358722543852183147731100103190968943768133225104046912983081408474044872060667367099306574862241835547071923358323) (16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 + (18692744358722543852183147731100103190968943768133225104046912983081408474044872060667367099306574862241835547071923358323 : Int) * 1) * (16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 : Int) = (16368772278528164324238201893663882174014823865558002919393298791242636351559024662685977745216439236805074564862223367695788 : Int) * 1 * 16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH1)) = N3.frac (16368772278528164324238201893663882174014823865558002919393298791242636351559024662685977745216439236805074564862223367695788) (16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16368772278528164324238201893663882174014823865558002919393298791242636351559024662685977745216439236805074564862223367695788 : Int) * 16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 = (16368772278528164324238201893663882174014823865558002919393298791242636351559024662685977745216439236805074564862223367695788 : Int) * 16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082F03LogY ^ 2) * q11EdgeS005G016082F03LogH1)) = q11EdgeS005G016082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F03LogY ^ 2) 0 5 q11EdgeS005G016082F03LogH1 q11EdgeS005G016082F03LogH0 q11EdgeS005G016082F03LogH1_exact hBridge32
theorem q11EdgeS005G016082F03LogP0_exact : (q11EdgeS005G016082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082F03LogP0 := by
  have hBridge1 : q11EdgeS005G016082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082F03LogP1_exact : (q11EdgeS005G016082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082F03LogP1 := by
  have hBridge1 : q11EdgeS005G016082F03LogP1 = N3.frac (4668147920343366803569) (1363839693606411011268721) := by simp only [q11EdgeS005G016082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge10 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4668147920343366803569 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1 * 1363839693606411011268721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F03LogP0 * (q11EdgeS005G016082F03LogY ^ 2)) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4668147920343366803569 : Int) * 1363839693606411011268721 = (4668147920343366803569 : Int) * 1363839693606411011268721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F03LogP0 * (q11EdgeS005G016082F03LogY ^ 2)) = q11EdgeS005G016082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F03LogY ^ 2) 0 q11EdgeS005G016082F03LogP0 q11EdgeS005G016082F03LogP1 q11EdgeS005G016082F03LogP0_exact hBridge19
theorem q11EdgeS005G016082F03LogP2_exact : (q11EdgeS005G016082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082F03LogP2 := by
  have hBridge1 : q11EdgeS005G016082F03LogP2 = N3.frac (21791605006206100459873252614753192231137761) (1860058709856429064248838292873258867646072975841) := by simp only [q11EdgeS005G016082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F03LogP1 = N3.frac (4668147920343366803569) (1363839693606411011268721) := by simp only [q11EdgeS005G016082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge10 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge9.trans hBridge8
  have hInt11 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1860058709856429064248838292873258867646072975841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4668147920343366803569 : Int) * (4668147920343366803569 : Int) * (1860058709856429064248838292873258867646072975841 : Int) = (21791605006206100459873252614753192231137761 : Int) * 1363839693606411011268721 * 1363839693606411011268721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F03LogP1 * (q11EdgeS005G016082F03LogY ^ 2)) = N3.frac (21791605006206100459873252614753192231137761) (1860058709856429064248838292873258867646072975841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1860058709856429064248838292873258867646072975841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1860058709856429064248838292873258867646072975841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21791605006206100459873252614753192231137761 : Int) * 1860058709856429064248838292873258867646072975841 = (21791605006206100459873252614753192231137761 : Int) * 1860058709856429064248838292873258867646072975841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F03LogP1 * (q11EdgeS005G016082F03LogY ^ 2)) = q11EdgeS005G016082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F03LogY ^ 2) 1 q11EdgeS005G016082F03LogP1 q11EdgeS005G016082F03LogP2 q11EdgeS005G016082F03LogP1_exact hBridge19
theorem q11EdgeS005G016082F03LogP3_exact : (q11EdgeS005G016082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082F03LogP3 := by
  have hBridge1 : q11EdgeS005G016082F03LogP3 = N3.frac (101726435590665108708687574779729455324352973233851896426665469009) (2536821900940528372324642543231160921290746879719751156445239761391969361) := by simp only [q11EdgeS005G016082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F03LogP2 = N3.frac (21791605006206100459873252614753192231137761) (1860058709856429064248838292873258867646072975841) := by simp only [q11EdgeS005G016082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge10 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge9.trans hBridge8
  have hInt11 : (1860058709856429064248838292873258867646072975841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2536821900940528372324642543231160921290746879719751156445239761391969361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21791605006206100459873252614753192231137761 : Int) * (4668147920343366803569 : Int) * (2536821900940528372324642543231160921290746879719751156445239761391969361 : Int) = (101726435590665108708687574779729455324352973233851896426665469009 : Int) * 1860058709856429064248838292873258867646072975841 * 1363839693606411011268721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F03LogP2 * (q11EdgeS005G016082F03LogY ^ 2)) = N3.frac (101726435590665108708687574779729455324352973233851896426665469009) (2536821900940528372324642543231160921290746879719751156445239761391969361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2536821900940528372324642543231160921290746879719751156445239761391969361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2536821900940528372324642543231160921290746879719751156445239761391969361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (101726435590665108708687574779729455324352973233851896426665469009 : Int) * 2536821900940528372324642543231160921290746879719751156445239761391969361 = (101726435590665108708687574779729455324352973233851896426665469009 : Int) * 2536821900940528372324642543231160921290746879719751156445239761391969361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F03LogP2 * (q11EdgeS005G016082F03LogY ^ 2)) = q11EdgeS005G016082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F03LogY ^ 2) 2 q11EdgeS005G016082F03LogP2 q11EdgeS005G016082F03LogP3 q11EdgeS005G016082F03LogP2_exact hBridge19
theorem q11EdgeS005G016082F03LogP4_exact : (q11EdgeS005G016082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082F03LogP4 := by
  have hBridge1 : q11EdgeS005G016082F03LogP4 = N3.frac (474874048746506779662268225009876472768293619676741872434602980511760786390888560093121) (3459818404112763360927015161673336368520639158020927377448791255201765006325870354406045369657281) := by simp only [q11EdgeS005G016082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F03LogP3 = N3.frac (101726435590665108708687574779729455324352973233851896426665469009) (2536821900940528372324642543231160921290746879719751156445239761391969361) := by simp only [q11EdgeS005G016082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge10 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge9.trans hBridge8
  have hInt11 : (2536821900940528372324642543231160921290746879719751156445239761391969361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3459818404112763360927015161673336368520639158020927377448791255201765006325870354406045369657281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (101726435590665108708687574779729455324352973233851896426665469009 : Int) * (4668147920343366803569 : Int) * (3459818404112763360927015161673336368520639158020927377448791255201765006325870354406045369657281 : Int) = (474874048746506779662268225009876472768293619676741872434602980511760786390888560093121 : Int) * 2536821900940528372324642543231160921290746879719751156445239761391969361 * 1363839693606411011268721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F03LogP3 * (q11EdgeS005G016082F03LogY ^ 2)) = N3.frac (474874048746506779662268225009876472768293619676741872434602980511760786390888560093121) (3459818404112763360927015161673336368520639158020927377448791255201765006325870354406045369657281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3459818404112763360927015161673336368520639158020927377448791255201765006325870354406045369657281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3459818404112763360927015161673336368520639158020927377448791255201765006325870354406045369657281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (474874048746506779662268225009876472768293619676741872434602980511760786390888560093121 : Int) * 3459818404112763360927015161673336368520639158020927377448791255201765006325870354406045369657281 = (474874048746506779662268225009876472768293619676741872434602980511760786390888560093121 : Int) * 3459818404112763360927015161673336368520639158020927377448791255201765006325870354406045369657281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F03LogP3 * (q11EdgeS005G016082F03LogY ^ 2)) = q11EdgeS005G016082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F03LogY ^ 2) 3 q11EdgeS005G016082F03LogP3 q11EdgeS005G016082F03LogP4 q11EdgeS005G016082F03LogP3_exact hBridge19
theorem q11EdgeS005G016082F03LogP5_exact : (q11EdgeS005G016082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082F03LogP5 := by
  have hBridge1 : q11EdgeS005G016082F03LogP5 = N3.frac (2216782303081040214962273241149167653588203050553238897141357059291946227936074439785495003123183930755148849) (4718637672198973096792501802578003483643248173676730070501948594014301570875896043470508045632650118886820412500765207601) := by simp only [q11EdgeS005G016082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F03LogP4 = N3.frac (474874048746506779662268225009876472768293619676741872434602980511760786390888560093121) (3459818404112763360927015161673336368520639158020927377448791255201765006325870354406045369657281) := by simp only [q11EdgeS005G016082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge10 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge9.trans hBridge8
  have hInt11 : (3459818404112763360927015161673336368520639158020927377448791255201765006325870354406045369657281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4718637672198973096792501802578003483643248173676730070501948594014301570875896043470508045632650118886820412500765207601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (474874048746506779662268225009876472768293619676741872434602980511760786390888560093121 : Int) * (4668147920343366803569 : Int) * (4718637672198973096792501802578003483643248173676730070501948594014301570875896043470508045632650118886820412500765207601 : Int) = (2216782303081040214962273241149167653588203050553238897141357059291946227936074439785495003123183930755148849 : Int) * 3459818404112763360927015161673336368520639158020927377448791255201765006325870354406045369657281 * 1363839693606411011268721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F03LogP4 * (q11EdgeS005G016082F03LogY ^ 2)) = N3.frac (2216782303081040214962273241149167653588203050553238897141357059291946227936074439785495003123183930755148849) (4718637672198973096792501802578003483643248173676730070501948594014301570875896043470508045632650118886820412500765207601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4718637672198973096792501802578003483643248173676730070501948594014301570875896043470508045632650118886820412500765207601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4718637672198973096792501802578003483643248173676730070501948594014301570875896043470508045632650118886820412500765207601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2216782303081040214962273241149167653588203050553238897141357059291946227936074439785495003123183930755148849 : Int) * 4718637672198973096792501802578003483643248173676730070501948594014301570875896043470508045632650118886820412500765207601 = (2216782303081040214962273241149167653588203050553238897141357059291946227936074439785495003123183930755148849 : Int) * 4718637672198973096792501802578003483643248173676730070501948594014301570875896043470508045632650118886820412500765207601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F03LogP4 * (q11EdgeS005G016082F03LogY ^ 2)) = q11EdgeS005G016082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F03LogY ^ 2) 4 q11EdgeS005G016082F03LogP4 q11EdgeS005G016082F03LogP5 q11EdgeS005G016082F03LogP4_exact hBridge19
theorem q11EdgeS005G016082F03LogP6_exact : (q11EdgeS005G016082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082F03LogP6 := by
  have hBridge1 : q11EdgeS005G016082F03LogP6 = N3.frac (10348267697981736924529751668121285802568421824515226161828520459482482001695620975721260317454672351364901467011204572669939442081) (6435465357091515945853607845828653004548765486478269983048552688068019197674395093212589755188855922252182538865055316517040442375565421962748321) := by simp only [q11EdgeS005G016082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F03LogP5 = N3.frac (2216782303081040214962273241149167653588203050553238897141357059291946227936074439785495003123183930755148849) (4718637672198973096792501802578003483643248173676730070501948594014301570875896043470508045632650118886820412500765207601) := by simp only [q11EdgeS005G016082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge10 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge9.trans hBridge8
  have hInt11 : (4718637672198973096792501802578003483643248173676730070501948594014301570875896043470508045632650118886820412500765207601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6435465357091515945853607845828653004548765486478269983048552688068019197674395093212589755188855922252182538865055316517040442375565421962748321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2216782303081040214962273241149167653588203050553238897141357059291946227936074439785495003123183930755148849 : Int) * (4668147920343366803569 : Int) * (6435465357091515945853607845828653004548765486478269983048552688068019197674395093212589755188855922252182538865055316517040442375565421962748321 : Int) = (10348267697981736924529751668121285802568421824515226161828520459482482001695620975721260317454672351364901467011204572669939442081 : Int) * 4718637672198973096792501802578003483643248173676730070501948594014301570875896043470508045632650118886820412500765207601 * 1363839693606411011268721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F03LogP5 * (q11EdgeS005G016082F03LogY ^ 2)) = N3.frac (10348267697981736924529751668121285802568421824515226161828520459482482001695620975721260317454672351364901467011204572669939442081) (6435465357091515945853607845828653004548765486478269983048552688068019197674395093212589755188855922252182538865055316517040442375565421962748321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6435465357091515945853607845828653004548765486478269983048552688068019197674395093212589755188855922252182538865055316517040442375565421962748321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6435465357091515945853607845828653004548765486478269983048552688068019197674395093212589755188855922252182538865055316517040442375565421962748321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10348267697981736924529751668121285802568421824515226161828520459482482001695620975721260317454672351364901467011204572669939442081 : Int) * 6435465357091515945853607845828653004548765486478269983048552688068019197674395093212589755188855922252182538865055316517040442375565421962748321 = (10348267697981736924529751668121285802568421824515226161828520459482482001695620975721260317454672351364901467011204572669939442081 : Int) * 6435465357091515945853607845828653004548765486478269983048552688068019197674395093212589755188855922252182538865055316517040442375565421962748321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F03LogP5 * (q11EdgeS005G016082F03LogY ^ 2)) = q11EdgeS005G016082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F03LogY ^ 2) 5 q11EdgeS005G016082F03LogP5 q11EdgeS005G016082F03LogP6 q11EdgeS005G016082F03LogP5_exact hBridge19
def q11EdgeS005G016082F03LogPositive : QI := ⟨((794323446915 : Rat) / 274877906944), ((1588646893831 : Rat) / 549755813888)⟩
theorem q11EdgeS005G016082F03LogPositive_exact : logPos q11EdgeS005G016082F03LogArgument q11EdgeS005G016082F03LogK = q11EdgeS005G016082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082F03LogArgument q11EdgeS005G016082F03LogK q11EdgeS005G016082F03LogDown q11EdgeS005G016082F03LogUp q11EdgeS005G016082F03LogY q11EdgeS005G016082F03LogH0 q11EdgeS005G016082F03LogP6 q11EdgeS005G016082F03LogPositive
    q11EdgeS005G016082F03LogDown_exact q11EdgeS005G016082F03LogUp_exact q11EdgeS005G016082F03LogY_exact q11EdgeS005G016082F03LogH0_exact q11EdgeS005G016082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F03LogDown = N3.frac (618079659801) (549755813888) := by simp only [q11EdgeS005G016082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082F03LogUp = N3.frac (1236159319603) (1099511627776) := by simp only [q11EdgeS005G016082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082F03LogY = N3.frac (68323845913) (1167835473689) := by simp only [q11EdgeS005G016082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082F03LogH0 = N3.frac (16368772278528164324238201893663882174014823865558002919393298791242636351559024662685977745216439236805074564862223367695788) (16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465) := by simp only [q11EdgeS005G016082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082F03LogP6 = N3.frac (10348267697981736924529751668121285802568421824515226161828520459482482001695620975721260317454672351364901467011204572669939442081) (6435465357091515945853607845828653004548765486478269983048552688068019197674395093212589755188855922252182538865055316517040442375565421962748321) := by simp only [q11EdgeS005G016082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (618079659801 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1167835473689 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1167835473689 ≤ (68323845913 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G016082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68323845913 : Int) * (16368772278528164324238201893663882174014823865558002919393298791242636351559024662685977745216439236805074564862223367695788 : Int) * (19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385 : Int) = (1118377474943144217719994677290875896670776278368220019228631906057631039879811298377923544169915167249997232986122073449034961171114444 : Int) * 1167835473689 * 16350079534169441780386018745932782070823854921789869694289251878259554943084979790625310378117132661942832729315151444337465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogH0) = N3.frac (1118377474943144217719994677290875896670776278368220019228631906057631039879811298377923544169915167249997232986122073449034961171114444) (19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1118377474943144217719994677290875896670776278368220019228631906057631039879811298377923544169915167249997232986122073449034961171114444 : Int) * (19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385 : Int) = (2236754949886288435439989354581751793341552556736440038457263812115262079759622596755847088339830334499994465972244146898069922342228888 : Int) * 1 * 19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogH0)) = N3.frac (2236754949886288435439989354581751793341552556736440038457263812115262079759622596755847088339830334499994465972244146898069922342228888) (19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (6435465357091515945853607845828653004548765486478269983048552688068019197674395093212589755188855922252182538865055316517040442375565421962748321 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7515564733708120059949044994082951864296020613601524950058736528755789457968022920868462065529406101617350550989566528013865750662038552997075349567324426169 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68323845913 : Int) * (10348267697981736924529751668121285802568421824515226161828520459482482001695620975721260317454672351364901467011204572669939442081 : Int) * (7515564733708120059949044994082951864296020613601524950058736528755789457968022920868462065529406101617350550989566528013865750662038552997075349567324426169 : Int) = (707033447663379414719673262956873445370119392377764638203118234202449060006647412272030103967934498096556923068501193867621953447783432064953 : Int) * 1167835473689 * 6435465357091515945853607845828653004548765486478269983048552688068019197674395093212589755188855922252182538865055316517040442375565421962748321 := by decide +kernel
  have hBridge31 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogP6) = N3.frac (707033447663379414719673262956873445370119392377764638203118234202449060006647412272030103967934498096556923068501193867621953447783432064953) (7515564733708120059949044994082951864296020613601524950058736528755789457968022920868462065529406101617350550989566528013865750662038552997075349567324426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1167835473689 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (68323845913 : Int) * (68323845913 : Int) * (1363839693606411011268721 : Int) = (4668147920343366803569 : Int) * 1167835473689 * 1167835473689 := by decide +kernel
  have hBridge36 : (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) = N3.frac (4668147920343366803569) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G016082F03LogY ^ 2) = (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogY) := pow_two q11EdgeS005G016082F03LogY
  have hBridge38 : (q11EdgeS005G016082F03LogY ^ 2) = N3.frac (4668147920343366803569) (1363839693606411011268721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1363839693606411011268721 - (4668147920343366803569 : Int) * 1) * (1363839693606411011268721 : Int) = (1359171545686067644465152 : Int) * 1 * 1363839693606411011268721 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G016082F03LogY ^ 2)) = N3.frac (1359171545686067644465152) (1363839693606411011268721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7515564733708120059949044994082951864296020613601524950058736528755789457968022920868462065529406101617350550989566528013865750662038552997075349567324426169 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1363839693606411011268721 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7489840472971073132677294304423347022827613754628862320605727084460935428587445123908205455924370249350171457422051098409879194804482867715779001781770518528 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1359171545686067644465152 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (707033447663379414719673262956873445370119392377764638203118234202449060006647412272030103967934498096556923068501193867621953447783432064953 : Int) * 1363839693606411011268721 * (7489840472971073132677294304423347022827613754628862320605727084460935428587445123908205455924370249350171457422051098409879194804482867715779001781770518528 : Int) = (707033447663379414719673262956873445370119392377764638203118234202449060006647412272030103967934498096556923068501193867621953447783432064953 : Int) * 7515564733708120059949044994082951864296020613601524950058736528755789457968022920868462065529406101617350550989566528013865750662038552997075349567324426169 * (1359171545686067644465152 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogP6) / ((1 : Rat) - (q11EdgeS005G016082F03LogY ^ 2))) = N3.frac (707033447663379414719673262956873445370119392377764638203118234202449060006647412272030103967934498096556923068501193867621953447783432064953) (7489840472971073132677294304423347022827613754628862320605727084460935428587445123908205455924370249350171457422051098409879194804482867715779001781770518528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (7489840472971073132677294304423347022827613754628862320605727084460935428587445123908205455924370249350171457422051098409879194804482867715779001781770518528 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3744920236485536566338647152211673511413806877314431160302863542230467714293722561954102727962185124675085728711025549204939597402241433857889500890885259264 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (707033447663379414719673262956873445370119392377764638203118234202449060006647412272030103967934498096556923068501193867621953447783432064953 : Int) * (3744920236485536566338647152211673511413806877314431160302863542230467714293722561954102727962185124675085728711025549204939597402241433857889500890885259264 : Int) = (707033447663379414719673262956873445370119392377764638203118234202449060006647412272030103967934498096556923068501193867621953447783432064953 : Int) * 1 * 7489840472971073132677294304423347022827613754628862320605727084460935428587445123908205455924370249350171457422051098409879194804482867715779001781770518528 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogP6) / ((1 : Rat) - (q11EdgeS005G016082F03LogY ^ 2)))) = N3.frac (707033447663379414719673262956873445370119392377764638203118234202449060006647412272030103967934498096556923068501193867621953447783432064953) (3744920236485536566338647152211673511413806877314431160302863542230467714293722561954102727962185124675085728711025549204939597402241433857889500890885259264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G016082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G016082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G016082F03LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G016082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1236159319603 : Int) * 549755813888 - (618079659801 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G016082F03LogUp - q11EdgeS005G016082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1236159319602 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (618079659801 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1236159319602 : Int) = (1 : Int) * 1099511627776 * (618079659801 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G016082F03LogUp - q11EdgeS005G016082F03LogDown) / q11EdgeS005G016082F03LogDown) = N3.frac (1) (1236159319602) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3744920236485536566338647152211673511413806877314431160302863542230467714293722561954102727962185124675085728711025549204939597402241433857889500890885259264 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2236754949886288435439989354581751793341552556736440038457263812115262079759622596755847088339830334499994465972244146898069922342228888 : Int) * 3744920236485536566338647152211673511413806877314431160302863542230467714293722561954102727962185124675085728711025549204939597402241433857889500890885259264 - (707033447663379414719673262956873445370119392377764638203118234202449060006647412272030103967934498096556923068501193867621953447783432064953 : Int) * 19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385) * (4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920 : Int) = (506688947092984087847510965314559140771935232769702635003530849179843444408381023118972262830970943476557806134410846025522821040952300502163587046174685597781 : Int) * 19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385 * 3744920236485536566338647152211673511413806877314431160302863542230467714293722561954102727962185124675085728711025549204939597402241433857889500890885259264 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogP6) / ((1 : Rat) - (q11EdgeS005G016082F03LogY ^ 2))))) = N3.frac (506688947092984087847510965314559140771935232769702635003530849179843444408381023118972262830970943476557806134410846025522821040952300502163587046174685597781) (4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G016082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (412500655473784898197282548981140413826269811944786833777409304740542431832241969972323288993484861278507615724681330617113612651785741434656369545838592000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((506688947092984087847510965314559140771935232769702635003530849179843444408381023118972262830970943476557806134410846025522821040952300502163587046174685597781 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920) * (412500655473784898197282548981140413826269811944786833777409304740542431832241969972323288993484861278507615724681330617113612651785741434656369545838592000000000000000000000 : Int) = (1192016288808083910417407499954365618009750498349188100492468457349734349901090345460858788710539119789899245733847806898237950930931188047343697487350382543688915880407936581 : Int) * 4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogP6) / ((1 : Rat) - (q11EdgeS005G016082F03LogY ^ 2))))) + ((q11EdgeS005G016082F03LogK : Rat) * L2.lo)) = N3.frac (1192016288808083910417407499954365618009750498349188100492468457349734349901090345460858788710539119789899245733847806898237950930931188047343697487350382543688915880407936581) (412500655473784898197282548981140413826269811944786833777409304740542431832241969972323288993484861278507615724681330617113612651785741434656369545838592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3744920236485536566338647152211673511413806877314431160302863542230467714293722561954102727962185124675085728711025549204939597402241433857889500890885259264 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2236754949886288435439989354581751793341552556736440038457263812115262079759622596755847088339830334499994465972244146898069922342228888 : Int) * 3744920236485536566338647152211673511413806877314431160302863542230467714293722561954102727962185124675085728711025549204939597402241433857889500890885259264 + (707033447663379414719673262956873445370119392377764638203118234202449060006647412272030103967934498096556923068501193867621953447783432064953 : Int) * 19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385) * (4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920 : Int) = (506688947092985721094775067721007143217172663147361439979327241816157693611502030776300878186493291866097972063101449072015109278710134708876051425902755639211 : Int) * 19094202877639594502785813711429244291834182959069486522151874085428680307847968808765901386941069322186461563478252603562615955044458385 * 3744920236485536566338647152211673511413806877314431160302863542230467714293722561954102727962185124675085728711025549204939597402241433857889500890885259264 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogP6) / ((1 : Rat) - (q11EdgeS005G016082F03LogY ^ 2))))) = N3.frac (506688947092985721094775067721007143217172663147361439979327241816157693611502030776300878186493291866097972063101449072015109278710134708876051425902755639211) (4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1236159319602 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((506688947092985721094775067721007143217172663147361439979327241816157693611502030776300878186493291866097972063101449072015109278710134708876051425902755639211 : Int) * 1236159319602 + (1 : Int) * 4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920) * (4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920 : Int) = (506688947096484770775954850038411578450595041201822133127661490400868310304495144037640451015236870514711217256405331296190047857463341689787998305459362656171 : Int) * 4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920 * 1236159319602 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogP6) / ((1 : Rat) - (q11EdgeS005G016082F03LogY ^ 2))))) + ((q11EdgeS005G016082F03LogUp - q11EdgeS005G016082F03LogDown) / q11EdgeS005G016082F03LogDown)) = N3.frac (506688947096484770775954850038411578450595041201822133127661490400868310304495144037640451015236870514711217256405331296190047857463341689787998305459362656171) (4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G016082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (412500655473784898197282548981140413826269811944786833777409304740542431832241969972323288993484861278507615724681330617113612651785741434656369545838592000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((506688947096484770775954850038411578450595041201822133127661490400868310304495144037640451015236870514711217256405331296190047857463341689787998305459362656171 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920) * (412500655473784898197282548981140413826269811944786833777409304740542431832241969972323288993484861278507615724681330617113612651785741434656369545838592000000000000000000000 : Int) = (1192016288808417761558931377691069072658258985886127476345707748444916533916050953989355812199947891807796028201230216999810571597736071930338466793464868521130078895212384699 : Int) * 4325382873140794734121137460804482905682946943298167990149807391276190210009249559056988650796323818999724016661234509331705234999588856105862373528972474449920 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogP6) / ((1 : Rat) - (q11EdgeS005G016082F03LogY ^ 2))))) + ((q11EdgeS005G016082F03LogUp - q11EdgeS005G016082F03LogDown) / q11EdgeS005G016082F03LogDown)) + ((q11EdgeS005G016082F03LogK : Rat) * L2.hi)) = N3.frac (1192016288808417761558931377691069072658258985886127476345707748444916533916050953989355812199947891807796028201230216999810571597736071930338466793464868521130078895212384699) (412500655473784898197282548981140413826269811944786833777409304740542431832241969972323288993484861278507615724681330617113612651785741434656369545838592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (412500655473784898197282548981140413826269811944786833777409304740542431832241969972323288993484861278507615724681330617113612651785741434656369545838592000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3177293787660 : Int) * 412500655473784898197282548981140413826269811944786833777409304740542431832241969972323288993484861278507615724681330617113612651785741434656369545838592000000000000000000000 ≤ (1192016288808083910417407499954365618009750498349188100492468457349734349901090345460858788710539119789899245733847806898237950930931188047343697487350382543688915880407936581 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1192016288808083910417407499954365618009750498349188100492468457349734349901090345460858788710539119789899245733847806898237950930931188047343697487350382543688915880407936581 : Int) * 1099511627776 < ((3177293787660 : Int)+1) * 412500655473784898197282548981140413826269811944786833777409304740542431832241969972323288993484861278507615724681330617113612651785741434656369545838592000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogP6) / ((1 : Rat) - (q11EdgeS005G016082F03LogY ^ 2))))) + ((q11EdgeS005G016082F03LogK : Rat) * L2.lo))) = N3.frac (3177293787660) 1099511627776 := root129_rdn_cert (3177293787660 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (412500655473784898197282548981140413826269811944786833777409304740542431832241969972323288993484861278507615724681330617113612651785741434656369545838592000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3177293787662 : Int)-1) * 412500655473784898197282548981140413826269811944786833777409304740542431832241969972323288993484861278507615724681330617113612651785741434656369545838592000000000000000000000 < (1192016288808417761558931377691069072658258985886127476345707748444916533916050953989355812199947891807796028201230216999810571597736071930338466793464868521130078895212384699 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1192016288808417761558931377691069072658258985886127476345707748444916533916050953989355812199947891807796028201230216999810571597736071930338466793464868521130078895212384699 : Int) * 1099511627776 ≤ (3177293787662 : Int) * 412500655473784898197282548981140413826269811944786833777409304740542431832241969972323288993484861278507615724681330617113612651785741434656369545838592000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogP6) / ((1 : Rat) - (q11EdgeS005G016082F03LogY ^ 2))))) + ((q11EdgeS005G016082F03LogUp - q11EdgeS005G016082F03LogDown) / q11EdgeS005G016082F03LogDown)) + ((q11EdgeS005G016082F03LogK : Rat) * L2.hi))) = N3.frac (3177293787662) 1099511627776 := root129_rup_cert (3177293787662 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G016082F03LogPositive.lo = N3.frac (794323446915) (274877906944) := by simp only [q11EdgeS005G016082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G016082F03LogPositive.hi = N3.frac (1588646893831) (549755813888) := by simp only [q11EdgeS005G016082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3177293787660 : Int) * 274877906944 = (794323446915 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogP6) / ((1 : Rat) - (q11EdgeS005G016082F03LogY ^ 2))))) + ((q11EdgeS005G016082F03LogK : Rat) * L2.lo))) = q11EdgeS005G016082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3177293787662 : Int) * 549755813888 = (1588646893831 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082F03LogY * q11EdgeS005G016082F03LogP6) / ((1 : Rat) - (q11EdgeS005G016082F03LogY ^ 2))))) + ((q11EdgeS005G016082F03LogUp - q11EdgeS005G016082F03LogDown) / q11EdgeS005G016082F03LogDown)) + ((q11EdgeS005G016082F03LogK : Rat) * L2.hi))) = q11EdgeS005G016082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G016082F03LogValue : QI := ⟨((794323446915 : Rat) / 274877906944), ((1588646893831 : Rat) / 549755813888)⟩
theorem q11EdgeS005G016082F03LogValue_exact : logI q11EdgeS005G016082F03LogArgument = q11EdgeS005G016082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082F03LogArgument q11EdgeS005G016082F03LogK q11EdgeS005G016082F03LogPositive q11EdgeS005G016082F03LogValue q11EdgeS005G016082F03LogK_exact q11EdgeS005G016082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F03LogArgument = N3.frac (508525829673933100595699187595833713838441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28269518635485465554585214488736025000000 < (508525829673933100595699187595833713838441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082F03LogPositive.lo = N3.frac (794323446915) (274877906944) := by simp only [q11EdgeS005G016082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082F03LogPositive.hi = N3.frac (1588646893831) (549755813888) := by simp only [q11EdgeS005G016082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082F03LogValue.lo = N3.frac (794323446915) (274877906944) := by simp only [q11EdgeS005G016082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082F03LogValue.hi = N3.frac (1588646893831) (549755813888) := by simp only [q11EdgeS005G016082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (794323446915 : Int) * 274877906944 = (794323446915 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082F03LogPositive.lo = q11EdgeS005G016082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1588646893831 : Int) * 549755813888 = (1588646893831 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082F03LogPositive.hi = q11EdgeS005G016082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082F03AtanMagnitude : Rat := ((230350007238895505743 : Rat) / 58666379885000000000)
def q11EdgeS005G016082F03AtanReduced : Rat := ((58666379885000000000 : Rat) / 230350007238895505743)
def q11EdgeS005G016082F03AtanRatio : Rat := ((4315512301104494257 : Rat) / 980066408840582022972)
def q11EdgeS005G016082F03AtanDown : Rat := ((4841463713 : Rat) / 1099511627776)
def q11EdgeS005G016082F03AtanUp : Rat := ((2420731857 : Rat) / 549755813888)
def q11EdgeS005G016082F03AtanIndex : Nat := 1
theorem q11EdgeS005G016082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082F03AtanArgument = q11EdgeS005G016082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082F03AtanArgument = N3.frac (230350007238895505743) (58666379885000000000) := by simp only [q11EdgeS005G016082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 58666379885000000000 ≤ (230350007238895505743 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G016082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082F03AtanMagnitude = N3.frac (230350007238895505743) (58666379885000000000) := by simp only [q11EdgeS005G016082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (230350007238895505743 : Int) * 58666379885000000000 = (230350007238895505743 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082F03AtanArgument = q11EdgeS005G016082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082F03AtanMagnitude = q11EdgeS005G016082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G016082F03AtanMagnitude = N3.frac (230350007238895505743) (58666379885000000000) := by simp only [q11EdgeS005G016082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 58666379885000000000 < (230350007238895505743 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G016082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (230350007238895505743 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (230350007238895505743 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 58666379885000000000 * (230350007238895505743 : Int) = (58666379885000000000 : Int) * 1 * (230350007238895505743 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G016082F03AtanMagnitude) = N3.frac (58666379885000000000) (230350007238895505743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G016082F03AtanReduced = N3.frac (58666379885000000000) (230350007238895505743) := by simp only [q11EdgeS005G016082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (230350007238895505743 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (230350007238895505743 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (58666379885000000000 : Int) * 230350007238895505743 = (58666379885000000000 : Int) * 230350007238895505743 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G016082F03AtanMagnitude) = q11EdgeS005G016082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G016082F03AtanIndex_exact : atIdx q11EdgeS005G016082F03AtanReduced = q11EdgeS005G016082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G016082F03AtanReduced = N3.frac (58666379885000000000) (230350007238895505743) := by simp only [q11EdgeS005G016082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (230350007238895505743 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 230350007238895505743 ≤ (58666379885000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (230350007238895505743 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (58666379885000000000 : Int) * 8 < (3 : Int) * 230350007238895505743 := by decide +kernel
  have hBridge25 : q11EdgeS005G016082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G016082F03AtanIndex]
theorem q11EdgeS005G016082F03AtanRatio_exact : (q11EdgeS005G016082F03AtanReduced - (q11EdgeS005G016082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082F03AtanReduced * ((q11EdgeS005G016082F03AtanIndex : Rat) / 4)) = q11EdgeS005G016082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G016082F03AtanReduced = N3.frac (58666379885000000000) (230350007238895505743) := by simp only [q11EdgeS005G016082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G016082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G016082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G016082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (230350007238895505743 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (921400028955582022972 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((58666379885000000000 : Int) * 4 - (1 : Int) * 230350007238895505743) * (921400028955582022972 : Int) = (4315512301104494257 : Int) * 230350007238895505743 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082F03AtanReduced - ((q11EdgeS005G016082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4315512301104494257) (921400028955582022972) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (230350007238895505743 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (230350007238895505743 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58666379885000000000 : Int) * (1 : Int) * (230350007238895505743 : Int) = (14666594971250000000 : Int) * 230350007238895505743 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F03AtanReduced * ((q11EdgeS005G016082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (14666594971250000000) (230350007238895505743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (230350007238895505743 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (230350007238895505743 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 230350007238895505743 + (14666594971250000000 : Int) * 1) * (230350007238895505743 : Int) = (245016602210145505743 : Int) * 1 * 230350007238895505743 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082F03AtanReduced * ((q11EdgeS005G016082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (245016602210145505743) (230350007238895505743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (921400028955582022972 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (230350007238895505743 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (980066408840582022972 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (245016602210145505743 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4315512301104494257 : Int) * 230350007238895505743 * (980066408840582022972 : Int) = (4315512301104494257 : Int) * 921400028955582022972 * (245016602210145505743 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082F03AtanReduced - ((q11EdgeS005G016082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082F03AtanReduced * ((q11EdgeS005G016082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4315512301104494257) (980066408840582022972) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082F03AtanRatio = N3.frac (4315512301104494257) (980066408840582022972) := by simp only [q11EdgeS005G016082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (980066408840582022972 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (980066408840582022972 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4315512301104494257 : Int) * 980066408840582022972 = (4315512301104494257 : Int) * 980066408840582022972 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082F03AtanReduced - ((q11EdgeS005G016082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082F03AtanReduced * ((q11EdgeS005G016082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082F03AtanDown_exact : rdn q11EdgeS005G016082F03AtanRatio = q11EdgeS005G016082F03AtanDown := by
  have hBridge1 : q11EdgeS005G016082F03AtanRatio = N3.frac (4315512301104494257) (980066408840582022972) := by simp only [q11EdgeS005G016082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (980066408840582022972 : Nat) := by decide +kernel
  have hInt3 : (4841463713 : Int) * 980066408840582022972 ≤ (4315512301104494257 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4315512301104494257 : Int) * 1099511627776 < ((4841463713 : Int)+1) * 980066408840582022972 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082F03AtanRatio) = N3.frac (4841463713) 1099511627776 := root129_rdn_cert (4841463713 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4841463713 : Int) * 1099511627776 = (4841463713 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082F03AtanRatio) = q11EdgeS005G016082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082F03AtanUp_exact : rup q11EdgeS005G016082F03AtanRatio = q11EdgeS005G016082F03AtanUp := by
  have hBridge1 : q11EdgeS005G016082F03AtanRatio = N3.frac (4315512301104494257) (980066408840582022972) := by simp only [q11EdgeS005G016082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (980066408840582022972 : Nat) := by decide +kernel
  have hInt3 : ((4841463714 : Int)-1) * 980066408840582022972 < (4315512301104494257 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4315512301104494257 : Int) * 1099511627776 ≤ (4841463714 : Int) * 980066408840582022972 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082F03AtanRatio) = N3.frac (4841463714) 1099511627776 := root129_rup_cert (4841463714 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082F03AtanUp = N3.frac (2420731857) (549755813888) := by simp only [q11EdgeS005G016082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4841463714 : Int) * 549755813888 = (2420731857 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082F03AtanRatio) = q11EdgeS005G016082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082F03AtanH0 : Rat := ((8947438000804878486540410443952525818613505468144370859759209710038815703344272095512051668932647606465362479369233596612613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G016082F03AtanH1 : Rat := ((2467036326644283948184810805851445838233197630796200808563884406276405272603342567712074795565031483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G016082F03AtanH2 : Rat := ((1224408058801692304190861876721168468016486032359272465849469816142509019013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G016082F03AtanH3 : Rat := ((144686480185667482546539601705442183252295324486079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G016082F03AtanH4 : Rat := ((13297973057822962260050615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G016082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082F03AtanP1 : Rat := ((23439770884295746369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G016082F03AtanP2 : Rat := ((549422859108278595714357306306776684161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G016082F03AtanP3 : Rat := ((12878345936092752646812671541665193827795921772758475561409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G016082F03AtanP4 : Rat := ((301865478110715352263498931447089190192624470351297634965841594476817948273921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G016082F03AtanP5 : Rat := ((7075657644793560661475458794723078927039073955304886653377338570753287647515360875192205953142849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G016082F03AtanP6 : Rat := ((165851794049676717440275026857304363397992912981050421564158229411845995216691345201648246854771977370750697730065281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G016082F03AtanH6_exact : hsum (-q11EdgeS005G016082F03AtanDown ^ 2) 6 0 = q11EdgeS005G016082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge8 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (-23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082F03AtanH5_exact : hsum (-q11EdgeS005G016082F03AtanDown ^ 2) 5 1 = q11EdgeS005G016082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge8 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (-23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-23439770884295746369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH6)) = q11EdgeS005G016082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F03AtanDown ^ 2) 5 0 q11EdgeS005G016082F03AtanH6 q11EdgeS005G016082F03AtanH5 q11EdgeS005G016082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_964b3a2a08fe84c5 : q11EdgeS005G016082F03AtanH4 = N3.frac (13297973057822962260050615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanH4_exact : hsum (-q11EdgeS005G016082F03AtanDown ^ 2) 4 2 = q11EdgeS005G016082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge8 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (-23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F03AtanH4 = N3.frac (13297973057822962260050615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_964b3a2a08fe84c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23439770884295746369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-23439770884295746369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH5) = N3.frac (-23439770884295746369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-23439770884295746369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297973057822962260050615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH5)) = N3.frac (13297973057822962260050615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297973057822962260050615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297973057822962260050615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH5)) = q11EdgeS005G016082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F03AtanDown ^ 2) 4 1 q11EdgeS005G016082F03AtanH5 q11EdgeS005G016082F03AtanH4 q11EdgeS005G016082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b086a0a209e0baca : q11EdgeS005G016082F03AtanH3 = N3.frac (144686480185667482546539601705442183252295324486079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanH3_exact : hsum (-q11EdgeS005G016082F03AtanDown ^ 2) 3 3 = q11EdgeS005G016082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge8 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (-23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F03AtanH3 = N3.frac (144686480185667482546539601705442183252295324486079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b086a0a209e0baca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F03AtanH4 = N3.frac (13297973057822962260050615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_964b3a2a08fe84c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-23439770884295746369 : Int) * (13297973057822962260050615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-311701441700907946456676209976527663142466935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH4) = N3.frac (-311701441700907946456676209976527663142466935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-311701441700907946456676209976527663142466935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686480185667482546539601705442183252295324486079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH4)) = N3.frac (144686480185667482546539601705442183252295324486079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686480185667482546539601705442183252295324486079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686480185667482546539601705442183252295324486079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH4)) = q11EdgeS005G016082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F03AtanDown ^ 2) 3 2 q11EdgeS005G016082F03AtanH4 q11EdgeS005G016082F03AtanH3 q11EdgeS005G016082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_51684db22182f05a : q11EdgeS005G016082F03AtanH2 = N3.frac (1224408058801692304190861876721168468016486032359272465849469816142509019013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanH2_exact : hsum (-q11EdgeS005G016082F03AtanDown ^ 2) 2 4 = q11EdgeS005G016082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge8 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (-23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F03AtanH2 = N3.frac (1224408058801692304190861876721168468016486032359272465849469816142509019013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51684db22182f05a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F03AtanH3 = N3.frac (144686480185667482546539601705442183252295324486079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b086a0a209e0baca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23439770884295746369 : Int) * (144686480185667482546539601705442183252295324486079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-3391417945607242072658258734812690392061635106294425760656270655297151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH3) = N3.frac (-3391417945607242072658258734812690392061635106294425760656270655297151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-3391417945607242072658258734812690392061635106294425760656270655297151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224408058801692304190861876721168468016486032359272465849469816142509019013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH3)) = N3.frac (1224408058801692304190861876721168468016486032359272465849469816142509019013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224408058801692304190861876721168468016486032359272465849469816142509019013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224408058801692304190861876721168468016486032359272465849469816142509019013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH3)) = q11EdgeS005G016082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F03AtanDown ^ 2) 2 3 q11EdgeS005G016082F03AtanH3 q11EdgeS005G016082F03AtanH2 q11EdgeS005G016082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c10a853e8f8082e5 : q11EdgeS005G016082F03AtanH1 = N3.frac (2467036326644283948184810805851445838233197630796200808563884406276405272603342567712074795565031483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanH1_exact : hsum (-q11EdgeS005G016082F03AtanDown ^ 2) 1 5 = q11EdgeS005G016082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge8 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (-23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F03AtanH1 = N3.frac (2467036326644283948184810805851445838233197630796200808563884406276405272603342567712074795565031483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c10a853e8f8082e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F03AtanH2 = N3.frac (1224408058801692304190861876721168468016486032359272465849469816142509019013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51684db22182f05a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23439770884295746369 : Int) * (1224408058801692304190861876721168468016486032359272465849469816142509019013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-28699844367196981439264774386854132926092525733140724948650758258510673297267564446414846713797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH2) = N3.frac (-28699844367196981439264774386854132926092525733140724948650758258510673297267564446414846713797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-28699844367196981439264774386854132926092525733140724948650758258510673297267564446414846713797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467036326644283948184810805851445838233197630796200808563884406276405272603342567712074795565031483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH2)) = N3.frac (2467036326644283948184810805851445838233197630796200808563884406276405272603342567712074795565031483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467036326644283948184810805851445838233197630796200808563884406276405272603342567712074795565031483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467036326644283948184810805851445838233197630796200808563884406276405272603342567712074795565031483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH2)) = q11EdgeS005G016082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F03AtanDown ^ 2) 1 4 q11EdgeS005G016082F03AtanH2 q11EdgeS005G016082F03AtanH1 q11EdgeS005G016082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9af00e19ac7a20ae : q11EdgeS005G016082F03AtanH0 = N3.frac (8947438000804878486540410443952525818613505468144370859759209710038815703344272095512051668932647606465362479369233596612613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanH0_exact : hsum (-q11EdgeS005G016082F03AtanDown ^ 2) 0 6 = q11EdgeS005G016082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge8 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (-23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F03AtanH0 = N3.frac (8947438000804878486540410443952525818613505468144370859759209710038815703344272095512051668932647606465362479369233596612613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9af00e19ac7a20ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F03AtanH1 = N3.frac (2467036326644283948184810805851445838233197630796200808563884406276405272603342567712074795565031483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c10a853e8f8082e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23439770884295746369 : Int) * (2467036326644283948184810805851445838233197630796200808563884406276405272603342567712074795565031483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-57826766259776617349487037910325938925104008888612199024960374528306944082643879669480183029979460042011516336467935227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH1) = N3.frac (-57826766259776617349487037910325938925104008888612199024960374528306944082643879669480183029979460042011516336467935227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-57826766259776617349487037910325938925104008888612199024960374528306944082643879669480183029979460042011516336467935227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947438000804878486540410443952525818613505468144370859759209710038815703344272095512051668932647606465362479369233596612613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH1)) = N3.frac (8947438000804878486540410443952525818613505468144370859759209710038815703344272095512051668932647606465362479369233596612613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947438000804878486540410443952525818613505468144370859759209710038815703344272095512051668932647606465362479369233596612613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947438000804878486540410443952525818613505468144370859759209710038815703344272095512051668932647606465362479369233596612613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082F03AtanDown ^ 2)) * q11EdgeS005G016082F03AtanH1)) = q11EdgeS005G016082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F03AtanDown ^ 2) 0 5 q11EdgeS005G016082F03AtanH1 q11EdgeS005G016082F03AtanH0 q11EdgeS005G016082F03AtanH1_exact hBridge33
theorem q11EdgeS005G016082F03AtanP0_exact : (q11EdgeS005G016082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G016082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_92b99c69536b9a52 : q11EdgeS005G016082F03AtanP1 = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanP1_exact : (q11EdgeS005G016082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G016082F03AtanP1 = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92b99c69536b9a52
  have hBridge2 : q11EdgeS005G016082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge10 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23439770884295746369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F03AtanP0 * (q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23439770884295746369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (23439770884295746369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F03AtanP0 * (q11EdgeS005G016082F03AtanDown ^ 2)) = q11EdgeS005G016082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F03AtanDown ^ 2) 0 q11EdgeS005G016082F03AtanP0 q11EdgeS005G016082F03AtanP1 q11EdgeS005G016082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a9879448273fa5fd : q11EdgeS005G016082F03AtanP2 = N3.frac (549422859108278595714357306306776684161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanP2_exact : (q11EdgeS005G016082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G016082F03AtanP2 = N3.frac (549422859108278595714357306306776684161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9879448273fa5fd
  have hBridge2 : q11EdgeS005G016082F03AtanP1 = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92b99c69536b9a52
  have hBridge3 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge10 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23439770884295746369 : Int) * (23439770884295746369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (549422859108278595714357306306776684161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F03AtanP1 * (q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (549422859108278595714357306306776684161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (549422859108278595714357306306776684161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (549422859108278595714357306306776684161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F03AtanP1 * (q11EdgeS005G016082F03AtanDown ^ 2)) = q11EdgeS005G016082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F03AtanDown ^ 2) 1 q11EdgeS005G016082F03AtanP1 q11EdgeS005G016082F03AtanP2 q11EdgeS005G016082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6d4381e577583107 : q11EdgeS005G016082F03AtanP3 = N3.frac (12878345936092752646812671541665193827795921772758475561409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanP3_exact : (q11EdgeS005G016082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G016082F03AtanP3 = N3.frac (12878345936092752646812671541665193827795921772758475561409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d4381e577583107
  have hBridge2 : q11EdgeS005G016082F03AtanP2 = N3.frac (549422859108278595714357306306776684161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9879448273fa5fd
  have hBridge3 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge10 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (549422859108278595714357306306776684161 : Int) * (23439770884295746369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (12878345936092752646812671541665193827795921772758475561409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F03AtanP2 * (q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (12878345936092752646812671541665193827795921772758475561409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12878345936092752646812671541665193827795921772758475561409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (12878345936092752646812671541665193827795921772758475561409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F03AtanP2 * (q11EdgeS005G016082F03AtanDown ^ 2)) = q11EdgeS005G016082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F03AtanDown ^ 2) 2 q11EdgeS005G016082F03AtanP2 q11EdgeS005G016082F03AtanP3 q11EdgeS005G016082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a6059fa63bb85164 : q11EdgeS005G016082F03AtanP4 = N3.frac (301865478110715352263498931447089190192624470351297634965841594476817948273921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanP4_exact : (q11EdgeS005G016082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G016082F03AtanP4 = N3.frac (301865478110715352263498931447089190192624470351297634965841594476817948273921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6059fa63bb85164
  have hBridge2 : q11EdgeS005G016082F03AtanP3 = N3.frac (12878345936092752646812671541665193827795921772758475561409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d4381e577583107
  have hBridge3 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge10 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12878345936092752646812671541665193827795921772758475561409 : Int) * (23439770884295746369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (301865478110715352263498931447089190192624470351297634965841594476817948273921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F03AtanP3 * (q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (301865478110715352263498931447089190192624470351297634965841594476817948273921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301865478110715352263498931447089190192624470351297634965841594476817948273921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (301865478110715352263498931447089190192624470351297634965841594476817948273921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F03AtanP3 * (q11EdgeS005G016082F03AtanDown ^ 2)) = q11EdgeS005G016082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F03AtanDown ^ 2) 3 q11EdgeS005G016082F03AtanP3 q11EdgeS005G016082F03AtanP4 q11EdgeS005G016082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7ab65312c9d6242c : q11EdgeS005G016082F03AtanP5 = N3.frac (7075657644793560661475458794723078927039073955304886653377338570753287647515360875192205953142849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanP5_exact : (q11EdgeS005G016082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G016082F03AtanP5 = N3.frac (7075657644793560661475458794723078927039073955304886653377338570753287647515360875192205953142849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ab65312c9d6242c
  have hBridge2 : q11EdgeS005G016082F03AtanP4 = N3.frac (301865478110715352263498931447089190192624470351297634965841594476817948273921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6059fa63bb85164
  have hBridge3 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge10 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301865478110715352263498931447089190192624470351297634965841594476817948273921 : Int) * (23439770884295746369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7075657644793560661475458794723078927039073955304886653377338570753287647515360875192205953142849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F03AtanP4 * (q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (7075657644793560661475458794723078927039073955304886653377338570753287647515360875192205953142849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7075657644793560661475458794723078927039073955304886653377338570753287647515360875192205953142849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7075657644793560661475458794723078927039073955304886653377338570753287647515360875192205953142849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F03AtanP4 * (q11EdgeS005G016082F03AtanDown ^ 2)) = q11EdgeS005G016082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F03AtanDown ^ 2) 4 q11EdgeS005G016082F03AtanP4 q11EdgeS005G016082F03AtanP5 q11EdgeS005G016082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d18fa16384d0788f : q11EdgeS005G016082F03AtanP6 = N3.frac (165851794049676717440275026857304363397992912981050421564158229411845995216691345201648246854771977370750697730065281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanP6_exact : (q11EdgeS005G016082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G016082F03AtanP6 = N3.frac (165851794049676717440275026857304363397992912981050421564158229411845995216691345201648246854771977370750697730065281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d18fa16384d0788f
  have hBridge2 : q11EdgeS005G016082F03AtanP5 = N3.frac (7075657644793560661475458794723078927039073955304886653377338570753287647515360875192205953142849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ab65312c9d6242c
  have hBridge3 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4841463713 : Int) * (4841463713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23439770884295746369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F03AtanDown ^ 2) = (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanDown) := pow_two q11EdgeS005G016082F03AtanDown
  have hBridge10 : (q11EdgeS005G016082F03AtanDown ^ 2) = N3.frac (23439770884295746369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7075657644793560661475458794723078927039073955304886653377338570753287647515360875192205953142849 : Int) * (23439770884295746369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (165851794049676717440275026857304363397992912981050421564158229411845995216691345201648246854771977370750697730065281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F03AtanP5 * (q11EdgeS005G016082F03AtanDown ^ 2)) = N3.frac (165851794049676717440275026857304363397992912981050421564158229411845995216691345201648246854771977370750697730065281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165851794049676717440275026857304363397992912981050421564158229411845995216691345201648246854771977370750697730065281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (165851794049676717440275026857304363397992912981050421564158229411845995216691345201648246854771977370750697730065281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F03AtanP5 * (q11EdgeS005G016082F03AtanDown ^ 2)) = q11EdgeS005G016082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F03AtanDown ^ 2) 5 q11EdgeS005G016082F03AtanP5 q11EdgeS005G016082F03AtanP6 q11EdgeS005G016082F03AtanP5_exact hBridge19
def q11EdgeS005G016082F03AtanSeries : QI := ⟨((680798177232039450661289005259776007230189654370032093591455708103757510483305368642594413326019473712361776338299691577773084560810093764208895015571087152727 : Rat) / (45045 * 2 ^ 520)), ((680798177372658614110272875327924604963631122500273254233578628359616715821666669967030493334116989431885632426818606708853339110790692117545165539875681216937 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G016082F03AtanShifted : QI := ⟨((3677133420040738600767219006171730700941874848043014635899996859623178869071496646610339736233322522295960421114595270969108249134382633791383761225802333317986177606977503399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3677133420054149089254291824991609461503322105049169890084149904643359990659682425022533880740181818387744379082555069358546169408793821306987630709154215326037801628924723033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G016082F03AtanPositive : QI := ⟨((19484239558406347840718676802873788995426110708882756667803632422029257163525019227586072066959705533098932446915298025051683046050938274100116141269460728817447118103221289127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19484239558419758329279474561660008611254930030835711523893584787531443211834342435836211384896089111853074855537667999820551811668612433315025106413367314590542333887800229721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G016082F03AtanValue : QI := ⟨((1452910505089 : Rat) / 1099511627776), ((1452910505091 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4322082436df3924 : q11EdgeS005G016082F03AtanSeries.lo = N3.frac (680798177232039450661289005259776007230189654370032093591455708103757510483305368642594413326019473712361776338299691577773084560810093764208895015571087152727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00439f1de0825c43 : q11EdgeS005G016082F03AtanSeries.hi = N3.frac (680798177372658614110272875327924604963631122500273254233578628359616715821666669967030493334116989431885632426818606708853339110790692117545165539875681216937) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanSeries_exact : atser q11EdgeS005G016082F03AtanRatio = q11EdgeS005G016082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082F03AtanRatio q11EdgeS005G016082F03AtanDown q11EdgeS005G016082F03AtanUp q11EdgeS005G016082F03AtanH0 q11EdgeS005G016082F03AtanP6 q11EdgeS005G016082F03AtanSeries
    q11EdgeS005G016082F03AtanDown_exact q11EdgeS005G016082F03AtanUp_exact q11EdgeS005G016082F03AtanH0_exact q11EdgeS005G016082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F03AtanDown = N3.frac (4841463713) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082F03AtanUp = N3.frac (2420731857) (549755813888) := by simp only [q11EdgeS005G016082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082F03AtanH0 = N3.frac (8947438000804878486540410443952525818613505468144370859759209710038815703344272095512051668932647606465362479369233596612613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9af00e19ac7a20ae
  have hBridge7 : q11EdgeS005G016082F03AtanP6 = N3.frac (165851794049676717440275026857304363397992912981050421564158229411845995216691345201648246854771977370750697730065281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d18fa16384d0788f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4841463713 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G016082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4841463713 : Int) * (8947438000804878486540410443952525818613505468144370859759209710038815703344272095512051668932647606465362479369233596612613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (43318696405214083985959756072522374045512906695748048962738825728710178049235866096820068309318502827718356635257855586620445557612069 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanH0) = N3.frac (43318696405214083985959756072522374045512906695748048962738825728710178049235866096820068309318502827718356635257855586620445557612069) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4841463713 : Int) * (165851794049676717440275026857304363397992912981050421564158229411845995216691345201648246854771977370750697730065281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (802965442627459146868045787269739504387948065228922272626224769087781718185982719714936654937444909329746650629542527082648353 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanP6) = N3.frac (802965442627459146868045787269739504387948065228922272626224769087781718185982719714936654937444909329746650629542527082648353) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (802965442627459146868045787269739504387948065228922272626224769087781718185982719714936654937444909329746650629542527082648353 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (802965442627459146868045787269739504387948065228922272626224769087781718185982719714936654937444909329746650629542527082648353 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanP6) / (13 : Rat)) = N3.frac (802965442627459146868045787269739504387948065228922272626224769087781718185982719714936654937444909329746650629542527082648353) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((43318696405214083985959756072522374045512906695748048962738825728710178049235866096820068309318502827718356635257855586620445557612069 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (802965442627459146868045787269739504387948065228922272626224769087781718185982719714936654937444909329746650629542527082648353 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (680798177232039450661289005259776007230189654370032093591455708103757510483305368642594413326019473712361776338299691577773084560810093764208895015571087152727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanH0) - ((q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanP6) / (13 : Rat))) = N3.frac (680798177232039450661289005259776007230189654370032093591455708103757510483305368642594413326019473712361776338299691577773084560810093764208895015571087152727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((43318696405214083985959756072522374045512906695748048962738825728710178049235866096820068309318502827718356635257855586620445557612069 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (802965442627459146868045787269739504387948065228922272626224769087781718185982719714936654937444909329746650629542527082648353 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (680798177232039450661289005265340557747597946257827650897235002869165990575341799991894150975797801019390636585924202596489577782465238053071624728253840239017 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanH0) + ((q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanP6) / (13 : Rat))) = N3.frac (680798177232039450661289005265340557747597946257827650897235002869165990575341799991894150975797801019390636585924202596489577782465238053071624728253840239017) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2420731857 : Int) * 1099511627776 - (4841463713 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G016082F03AtanUp - q11EdgeS005G016082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((680798177232039450661289005265340557747597946257827650897235002869165990575341799991894150975797801019390636585924202596489577782465238053071624728253840239017 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (680798177372658614110272875327924604963631122500273254233578628359616715821666669967030493334116989431885632426818606708853339110790692117545165539875681216937 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanH0) + ((q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G016082F03AtanUp - q11EdgeS005G016082F03AtanDown)) = N3.frac (680798177372658614110272875327924604963631122500273254233578628359616715821666669967030493334116989431885632426818606708853339110790692117545165539875681216937) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G016082F03AtanSeries.lo = N3.frac (680798177232039450661289005259776007230189654370032093591455708103757510483305368642594413326019473712361776338299691577773084560810093764208895015571087152727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4322082436df3924
  have hBridge52 : q11EdgeS005G016082F03AtanSeries.hi = N3.frac (680798177372658614110272875327924604963631122500273254233578628359616715821666669967030493334116989431885632426818606708853339110790692117545165539875681216937) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00439f1de0825c43
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (680798177232039450661289005259776007230189654370032093591455708103757510483305368642594413326019473712361776338299691577773084560810093764208895015571087152727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (680798177232039450661289005259776007230189654370032093591455708103757510483305368642594413326019473712361776338299691577773084560810093764208895015571087152727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanH0) - ((q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanP6) / (13 : Rat))) = q11EdgeS005G016082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (680798177372658614110272875327924604963631122500273254233578628359616715821666669967030493334116989431885632426818606708853339110790692117545165539875681216937 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (680798177372658614110272875327924604963631122500273254233578628359616715821666669967030493334116989431885632426818606708853339110790692117545165539875681216937 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanH0) + ((q11EdgeS005G016082F03AtanDown * q11EdgeS005G016082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G016082F03AtanUp - q11EdgeS005G016082F03AtanDown)) = q11EdgeS005G016082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a87af5edef84fe69 : q11EdgeS005G016082F03AtanShifted.lo = N3.frac (3677133420040738600767219006171730700941874848043014635899996859623178869071496646610339736233322522295960421114595270969108249134382633791383761225802333317986177606977503399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a5a249957fce616 : q11EdgeS005G016082F03AtanShifted.hi = N3.frac (3677133420054149089254291824991609461503322105049169890084149904643359990659682425022533880740181818387744379082555069358546169408793821306987630709154215326037801628924723033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanShifted_exact : atanS q11EdgeS005G016082F03AtanReduced = q11EdgeS005G016082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082F03AtanReduced q11EdgeS005G016082F03AtanRatio q11EdgeS005G016082F03AtanIndex q11EdgeS005G016082F03AtanSeries q11EdgeS005G016082F03AtanShifted
    q11EdgeS005G016082F03AtanIndex_exact q11EdgeS005G016082F03AtanRatio_exact q11EdgeS005G016082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082F03AtanSeries.lo = N3.frac (680798177232039450661289005259776007230189654370032093591455708103757510483305368642594413326019473712361776338299691577773084560810093764208895015571087152727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4322082436df3924
  have hBridge9 : q11EdgeS005G016082F03AtanSeries.hi = N3.frac (680798177372658614110272875327924604963631122500273254233578628359616715821666669967030493334116989431885632426818606708853339110790692117545165539875681216937) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00439f1de0825c43
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (680798177232039450661289005259776007230189654370032093591455708103757510483305368642594413326019473712361776338299691577773084560810093764208895015571087152727 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3677133420040738600767219006171730700941874848043014635899996859623178869071496646610339736233322522295960421114595270969108249134382633791383761225802333317986177606977503399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G016082F03AtanSeries.lo) = N3.frac (3677133420040738600767219006171730700941874848043014635899996859623178869071496646610339736233322522295960421114595270969108249134382633791383761225802333317986177606977503399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (680798177372658614110272875327924604963631122500273254233578628359616715821666669967030493334116989431885632426818606708853339110790692117545165539875681216937 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3677133420054149089254291824991609461503322105049169890084149904643359990659682425022533880740181818387744379082555069358546169408793821306987630709154215326037801628924723033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G016082F03AtanSeries.hi) = N3.frac (3677133420054149089254291824991609461503322105049169890084149904643359990659682425022533880740181818387744379082555069358546169408793821306987630709154215326037801628924723033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082F03AtanShifted.lo = N3.frac (3677133420040738600767219006171730700941874848043014635899996859623178869071496646610339736233322522295960421114595270969108249134382633791383761225802333317986177606977503399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a87af5edef84fe69
  have hBridge21 : q11EdgeS005G016082F03AtanShifted.hi = N3.frac (3677133420054149089254291824991609461503322105049169890084149904643359990659682425022533880740181818387744379082555069358546169408793821306987630709154215326037801628924723033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a5a249957fce616
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3677133420040738600767219006171730700941874848043014635899996859623178869071496646610339736233322522295960421114595270969108249134382633791383761225802333317986177606977503399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3677133420040738600767219006171730700941874848043014635899996859623178869071496646610339736233322522295960421114595270969108249134382633791383761225802333317986177606977503399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G016082F03AtanSeries.lo) = q11EdgeS005G016082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3677133420054149089254291824991609461503322105049169890084149904643359990659682425022533880740181818387744379082555069358546169408793821306987630709154215326037801628924723033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3677133420054149089254291824991609461503322105049169890084149904643359990659682425022533880740181818387744379082555069358546169408793821306987630709154215326037801628924723033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G016082F03AtanSeries.hi) = q11EdgeS005G016082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_73fc341844e00bd2 : q11EdgeS005G016082F03AtanPositive.lo = N3.frac (19484239558406347840718676802873788995426110708882756667803632422029257163525019227586072066959705533098932446915298025051683046050938274100116141269460728817447118103221289127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0c3031e4d5cf4b0 : q11EdgeS005G016082F03AtanPositive.hi = N3.frac (19484239558419758329279474561660008611254930030835711523893584787531443211834342435836211384896089111853074855537667999820551811668612433315025106413367314590542333887800229721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F03AtanPositive_exact : atanP q11EdgeS005G016082F03AtanMagnitude = q11EdgeS005G016082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082F03AtanMagnitude q11EdgeS005G016082F03AtanReduced q11EdgeS005G016082F03AtanShifted q11EdgeS005G016082F03AtanPositive
    q11EdgeS005G016082F03AtanReduced_exact q11EdgeS005G016082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F03AtanMagnitude = N3.frac (230350007238895505743) (58666379885000000000) := by simp only [q11EdgeS005G016082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 58666379885000000000 < (230350007238895505743 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G016082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G016082F03AtanShifted.lo = N3.frac (3677133420040738600767219006171730700941874848043014635899996859623178869071496646610339736233322522295960421114595270969108249134382633791383761225802333317986177606977503399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a87af5edef84fe69
  have hBridge24 : q11EdgeS005G016082F03AtanShifted.hi = N3.frac (3677133420054149089254291824991609461503322105049169890084149904643359990659682425022533880740181818387744379082555069358546169408793821306987630709154215326037801628924723033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a5a249957fce616
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3677133420054149089254291824991609461503322105049169890084149904643359990659682425022533880740181818387744379082555069358546169408793821306987630709154215326037801628924723033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19484239558406347840718676802873788995426110708882756667803632422029257163525019227586072066959705533098932446915298025051683046050938274100116141269460728817447118103221289127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082F03AtanShifted.hi) = N3.frac (19484239558406347840718676802873788995426110708882756667803632422029257163525019227586072066959705533098932446915298025051683046050938274100116141269460728817447118103221289127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3677133420040738600767219006171730700941874848043014635899996859623178869071496646610339736233322522295960421114595270969108249134382633791383761225802333317986177606977503399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19484239558419758329279474561660008611254930030835711523893584787531443211834342435836211384896089111853074855537667999820551811668612433315025106413367314590542333887800229721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082F03AtanShifted.lo) = N3.frac (19484239558419758329279474561660008611254930030835711523893584787531443211834342435836211384896089111853074855537667999820551811668612433315025106413367314590542333887800229721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G016082F03AtanPositive.lo = N3.frac (19484239558406347840718676802873788995426110708882756667803632422029257163525019227586072066959705533098932446915298025051683046050938274100116141269460728817447118103221289127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73fc341844e00bd2
  have hBridge46 : q11EdgeS005G016082F03AtanPositive.hi = N3.frac (19484239558419758329279474561660008611254930030835711523893584787531443211834342435836211384896089111853074855537667999820551811668612433315025106413367314590542333887800229721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0c3031e4d5cf4b0
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19484239558406347840718676802873788995426110708882756667803632422029257163525019227586072066959705533098932446915298025051683046050938274100116141269460728817447118103221289127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19484239558406347840718676802873788995426110708882756667803632422029257163525019227586072066959705533098932446915298025051683046050938274100116141269460728817447118103221289127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082F03AtanShifted.hi) = q11EdgeS005G016082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19484239558419758329279474561660008611254930030835711523893584787531443211834342435836211384896089111853074855537667999820551811668612433315025106413367314590542333887800229721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19484239558419758329279474561660008611254930030835711523893584787531443211834342435836211384896089111853074855537667999820551811668612433315025106413367314590542333887800229721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082F03AtanShifted.lo) = q11EdgeS005G016082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G016082F03AtanValue_exact : atanI q11EdgeS005G016082F03AtanArgument = q11EdgeS005G016082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082F03AtanArgument q11EdgeS005G016082F03AtanMagnitude q11EdgeS005G016082F03AtanPositive q11EdgeS005G016082F03AtanValue
    q11EdgeS005G016082F03AtanMagnitude_exact q11EdgeS005G016082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F03AtanArgument = N3.frac (230350007238895505743) (58666379885000000000) := by simp only [q11EdgeS005G016082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 58666379885000000000 ≤ (230350007238895505743 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G016082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082F03AtanPositive.lo = N3.frac (19484239558406347840718676802873788995426110708882756667803632422029257163525019227586072066959705533098932446915298025051683046050938274100116141269460728817447118103221289127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73fc341844e00bd2
  have hBridge10 : q11EdgeS005G016082F03AtanPositive.hi = N3.frac (19484239558419758329279474561660008611254930030835711523893584787531443211834342435836211384896089111853074855537667999820551811668612433315025106413367314590542333887800229721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0c3031e4d5cf4b0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1452910505089 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19484239558406347840718676802873788995426110708882756667803632422029257163525019227586072066959705533098932446915298025051683046050938274100116141269460728817447118103221289127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10396001669096500503906909241915260299912842596046407384513675887536931433335863835596308335151696750412482523038219194289762131067782088242037802396999286472957197164899991552 rfl
  have hInt13 : (19484239558406347840718676802873788995426110708882756667803632422029257163525019227586072066959705533098932446915298025051683046050938274100116141269460728817447118103221289127 : Int) * 1099511627776 < ((1452910505089 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4348986324171670549567503747444660081247021500354577959713810080052103252568992696875381795730338525473686545614375145571257001043158664766680550129344905527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G016082F03AtanPositive.lo) = N3.frac (1452910505089) 1099511627776 := root129_rdn_cert (1452910505089 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1452910505091 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19484239558419758329279474561660008611254930030835711523893584787531443211834342435836211384896089111853074855537667999820551811668612433315025106413367314590542333887800229721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10396001782582500754601432049921847971446983612152774111896479582928830207436321346136120094953071281821662099412570708841479872513587808265695660933139187613317128443444330495 rfl
  have hInt17 : (19484239558419758329279474561660008611254930030835711523893584787531443211834342435836211384896089111853074855537667999820551811668612433315025106413367314590542333887800229721 : Int) * 1099511627776 ≤ (1452910505091 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4348986210685670298872980939438072409712880484248211232331006384660204478468535186335570035928963994064506969240023631019539259597352944743022691593205004386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G016082F03AtanPositive.hi) = N3.frac (1452910505091) 1099511627776 := root129_rup_cert (1452910505091 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G016082F03AtanValue.lo = N3.frac (1452910505089) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G016082F03AtanValue.hi = N3.frac (1452910505091) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1452910505089 : Int) * 1099511627776 = (1452910505089 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G016082F03AtanPositive.lo) = q11EdgeS005G016082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1452910505091 : Int) * 1099511627776 = (1452910505091 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G016082F03AtanPositive.hi) = q11EdgeS005G016082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G016082F03 : EV := ⟨⟨((3531248464861 : Rat) / 1099511627776), ((882812116217 : Rat) / 274877906944)⟩, ⟨((794323446915 : Rat) / 549755813888), ((1588646893831 : Rat) / 1099511627776)⟩, ⟨((1452910505089 : Rat) / 1099511627776), ((1452910505091 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G016082F03AtU_exact : edge q11EdgeS005G016082F03U q11EdgeS005G016082Y = q11EdgeS005G016082F03 := by
  refine q11Edge082_exact q11EdgeS005G016082F03U q11EdgeS005G016082Y q11EdgeS005G016082F03LogArgument q11EdgeS005G016082F03AtanArgument q11EdgeS005G016082F03LogValue q11EdgeS005G016082F03AtanValue q11EdgeS005G016082F03
    q11EdgeS005G016082F03LogArgument_exact q11EdgeS005G016082F03AtanArgument_exact q11EdgeS005G016082F03LogValue_exact q11EdgeS005G016082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F03U = N3.frac (691050021716686517229) (168135417552297605000) := by simp only [q11EdgeS005G016082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (168135417552297605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 168135417552297605000 ≤ (691050021716686517229 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G016082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082F03LogValue.lo = N3.frac (794323446915) (274877906944) := by simp only [q11EdgeS005G016082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082F03LogValue.hi = N3.frac (1588646893831) (549755813888) := by simp only [q11EdgeS005G016082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (794323446915 : Int) * (549755813888 : Int) = (794323446915 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.lo) = N3.frac (794323446915) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1588646893831 : Int) * (1099511627776 : Int) = (1588646893831 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.hi) = N3.frac (1588646893831) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082F03AtanValue.lo = N3.frac (1452910505089) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082F03AtanValue.hi = N3.frac (1452910505091) (1099511627776) := by simp only [q11EdgeS005G016082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((794323446915 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (244567633027 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.lo) - (1 : Rat)) = N3.frac (244567633027) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (92433423319862090641168138240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (691050021716686517229 : Int) * (244567633027 : Int) * (92433423319862090641168138240000 : Int) = (169008468114506968708060784922183 : Int) * 168135417552297605000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.lo) - (1 : Rat))) = N3.frac (169008468114506968708060784922183) (92433423319862090641168138240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (1452910505089 : Int) * (577708895749138066507300864 : Int) = (799096871535548435013421875 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082F03AtanValue.lo) = N3.frac (799096871535548435013421875) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (92433423319862090641168138240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (92433423319862090641168138240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((169008468114506968708060784922183 : Int) * 577708895749138066507300864 + (799096871535548435013421875 : Int) * 92433423319862090641168138240000) * (92433423319862090641168138240000 : Int) = (296863967560194718310208284922183 : Int) * 92433423319862090641168138240000 * 577708895749138066507300864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F03AtanValue.lo)) = N3.frac (296863967560194718310208284922183) (92433423319862090641168138240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1588646893831 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (489135266055 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.hi) - (1 : Rat)) = N3.frac (489135266055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (36973369327944836256467255296000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (691050021716686517229 : Int) * (489135266055 : Int) * (36973369327944836256467255296000 : Int) = (67603387245940997487567651272319 : Int) * 168135417552297605000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.hi) - (1 : Rat))) = N3.frac (67603387245940997487567651272319) (36973369327944836256467255296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (1452910505091 : Int) * (577708895749138066507300864 : Int) = (799096871536648429636265625 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082F03AtanValue.hi) = N3.frac (799096871536648429636265625) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (36973369327944836256467255296000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (36973369327944836256467255296000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((67603387245940997487567651272319 : Int) * 577708895749138066507300864 + (799096871536648429636265625 : Int) * 36973369327944836256467255296000) * (36973369327944836256467255296000 : Int) = (118745587024286496984288651272319 : Int) * 36973369327944836256467255296000 * 577708895749138066507300864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F03AtanValue.hi)) = N3.frac (118745587024286496984288651272319) (36973369327944836256467255296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (92433423319862090641168138240000 : Nat) := by decide +kernel
  have hInt79 : (3531248464861 : Int) * 92433423319862090641168138240000 ≤ (296863967560194718310208284922183 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (296863967560194718310208284922183 : Int) * 1099511627776 < ((3531248464861 : Int)+1) * 92433423319862090641168138240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F03AtanValue.lo))) = N3.frac (3531248464861) 1099511627776 := root129_rdn_cert (3531248464861 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (36973369327944836256467255296000 : Nat) := by decide +kernel
  have hInt83 : ((3531248464868 : Int)-1) * 36973369327944836256467255296000 < (118745587024286496984288651272319 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (118745587024286496984288651272319 : Int) * 1099511627776 ≤ (3531248464868 : Int) * 36973369327944836256467255296000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F03AtanValue.hi))) = N3.frac (3531248464868) 1099511627776 := root129_rup_cert (3531248464868 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082F03.g.lo = N3.frac (3531248464861) (1099511627776) := by simp only [q11EdgeS005G016082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3531248464861 : Int) * 1099511627776 = (3531248464861 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F03AtanValue.lo))) = q11EdgeS005G016082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082F03.g.hi = N3.frac (882812116217) (274877906944) := by simp only [q11EdgeS005G016082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3531248464868 : Int) * 274877906944 = (882812116217 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F03AtanValue.hi))) = q11EdgeS005G016082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082F03.l.lo = N3.frac (794323446915) (549755813888) := by simp only [q11EdgeS005G016082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (794323446915 : Int) * 549755813888 = (794323446915 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.lo) = q11EdgeS005G016082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082F03.l.hi = N3.frac (1588646893831) (1099511627776) := by simp only [q11EdgeS005G016082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1588646893831 : Int) * 1099511627776 = (1588646893831 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F03LogValue.hi) = q11EdgeS005G016082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082F03.a.lo = N3.frac (1452910505089) (1099511627776) := by simp only [q11EdgeS005G016082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1452910505089 : Int) * 1099511627776 = (1452910505089 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082F03AtanValue.lo = q11EdgeS005G016082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082F03.a.hi = N3.frac (1452910505091) (1099511627776) := by simp only [q11EdgeS005G016082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1452910505091 : Int) * 1099511627776 = (1452910505091 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082F03AtanValue.hi = q11EdgeS005G016082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082F03_exact : edge (q11EdgeS005G016082X + frequencyEdge 3) q11EdgeS005G016082Y = q11EdgeS005G016082F03 := by
  rw [q11EdgeS005G016082F03U_exact]
  exact q11EdgeS005G016082F03AtU_exact

end Li2Lean.P0.Q11Data
end
