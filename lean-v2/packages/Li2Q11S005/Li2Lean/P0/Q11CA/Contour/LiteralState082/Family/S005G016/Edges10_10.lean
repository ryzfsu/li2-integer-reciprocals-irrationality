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

def q11EdgeS005G016082F01U : Rat := ((354779186612091307229 : Rat) / 168135417552297605000)
def q11EdgeS005G016082F01LogArgument : Rat := ((156843968412437301366441839573306067658441 : Rat) / 28269518635485465554585214488736025000000)
def q11EdgeS005G016082F01AtanArgument : Rat := ((354779186612091307229 : Rat) / 175999139655000000000)
theorem q11EdgeS005G016082F01U_exact : q11EdgeS005G016082X + frequencyEdge 1 = q11EdgeS005G016082F01U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 2 + (3 : Int) * 168135417552297605000) * (168135417552297605000 : Int) = (354779186612091307229 : Int) * 168135417552297605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X + frequencyEdge 1) = N3.frac (354779186612091307229) (168135417552297605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082F01U = N3.frac (354779186612091307229) (168135417552297605000) := by simp only [q11EdgeS005G016082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (354779186612091307229 : Int) * 168135417552297605000 = (354779186612091307229 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X + frequencyEdge 1) = q11EdgeS005G016082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082F01LogArgument_exact : q11EdgeS005G016082F01U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082F01LogArgument := by
  have hBridge1 : q11EdgeS005G016082F01U = N3.frac (354779186612091307229) (168135417552297605000) := by simp only [q11EdgeS005G016082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354779186612091307229 : Int) * (354779186612091307229 : Int) * (28269518635485465554585214488736025000000 : Int) = (125868271253137107847416839573306067658441 : Int) * 168135417552297605000 * 168135417552297605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F01U * q11EdgeS005G016082F01U) = N3.frac (125868271253137107847416839573306067658441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01U ^ 2) = (q11EdgeS005G016082F01U * q11EdgeS005G016082F01U) := pow_two q11EdgeS005G016082F01U
  have hBridge8 : (q11EdgeS005G016082F01U ^ 2) = N3.frac (125868271253137107847416839573306067658441) (28269518635485465554585214488736025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((125868271253137107847416839573306067658441 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 28269518635485465554585214488736025000000) * (28269518635485465554585214488736025000000 : Int) = (156843968412437301366441839573306067658441 : Int) * 28269518635485465554585214488736025000000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082F01U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (156843968412437301366441839573306067658441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082F01LogArgument = N3.frac (156843968412437301366441839573306067658441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (156843968412437301366441839573306067658441 : Int) * 28269518635485465554585214488736025000000 = (156843968412437301366441839573306067658441 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082F01U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082F01AtanArgument_exact : q11EdgeS005G016082F01U / q11EdgeS005G016082Y = q11EdgeS005G016082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G016082F01U = N3.frac (354779186612091307229) (168135417552297605000) := by simp only [q11EdgeS005G016082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354779186612091307229 : Int) * 33627083510459521 * (175999139655000000000 : Int) = (354779186612091307229 : Int) * 168135417552297605000 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F01U / q11EdgeS005G016082Y) = N3.frac (354779186612091307229) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082F01AtanArgument = N3.frac (354779186612091307229) (175999139655000000000) := by simp only [q11EdgeS005G016082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (354779186612091307229 : Int) * 175999139655000000000 = (354779186612091307229 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082F01U / q11EdgeS005G016082Y) = q11EdgeS005G016082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082F01LogK : Int := 3
def q11EdgeS005G016082F01LogDown : Rat := ((381267031019 : Rat) / 549755813888)
def q11EdgeS005G016082F01LogUp : Rat := ((762534062039 : Rat) / 1099511627776)
def q11EdgeS005G016082F01LogY : Rat := ((-168488782869 : Rat) / 931022844907)
theorem q11EdgeS005G016082F01LogK_exact : logRed q11EdgeS005G016082F01LogArgument = q11EdgeS005G016082F01LogK := by
  have hBridge1 : q11EdgeS005G016082F01LogArgument = N3.frac (156843968412437301366441839573306067658441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28269518635485465554585214488736025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (10433772060721626013995707165853466551161 : Int) * 156843968412437301366441839573306067658441 + (-57888294336225466696199674890195129107008 : Int) * 28269518635485465554585214488736025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082F01LogArgument.num = (156843968412437301366441839573306067658441 : Int) ∧ q11EdgeS005G016082F01LogArgument.den = (28269518635485465554585214488736025000000 : Nat) := N3.canonical hInt2 (10433772060721626013995707165853466551161) (-57888294336225466696199674890195129107008) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 156843968412437301366441839573306067658441 := by decide +kernel
  have hInt6 : (156843968412437301366441839573306067658441 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 156843968412437301366441839573306067658441 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28269518635485465554585214488736025000000 := by decide +kernel
  have hInt9 : (28269518635485465554585214488736025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28269518635485465554585214488736025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (113078074541941862218340857954944100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (156843968412437301366441839573306067658441 : Int) * 1 * (113078074541941862218340857954944100000000 : Int) = (156843968412437301366441839573306067658441 : Int) * 28269518635485465554585214488736025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F01LogArgument / pow2z (2 : Int)) = N3.frac (156843968412437301366441839573306067658441) (113078074541941862218340857954944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (113078074541941862218340857954944100000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 113078074541941862218340857954944100000000 < (156843968412437301366441839573306067658441 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G016082F01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 134 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082F01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 156843968412437301366441839573306067658441 : Int) - (Nat.log2 28269518635485465554585214488736025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G016082F01LogArgument (2) he hBridge42
theorem q11EdgeS005G016082F01LogDown_exact : rdn (q11EdgeS005G016082F01LogArgument / pow2z q11EdgeS005G016082F01LogK) = q11EdgeS005G016082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G016082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G016082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F01LogArgument = N3.frac (156843968412437301366441839573306067658441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226156149083883724436681715909888200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (156843968412437301366441839573306067658441 : Int) * 1 * (226156149083883724436681715909888200000000 : Int) = (156843968412437301366441839573306067658441 : Int) * 28269518635485465554585214488736025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F01LogArgument / pow2z q11EdgeS005G016082F01LogK) = N3.frac (156843968412437301366441839573306067658441) (226156149083883724436681715909888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (226156149083883724436681715909888200000000 : Nat) := by decide +kernel
  have hInt17 : (762534062038 : Int) * 226156149083883724436681715909888200000000 ≤ (156843968412437301366441839573306067658441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (156843968412437301366441839573306067658441 : Int) * 1099511627776 < ((762534062038 : Int)+1) * 226156149083883724436681715909888200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082F01LogArgument / pow2z q11EdgeS005G016082F01LogK)) = N3.frac (762534062038) 1099511627776 := root129_rdn_cert (762534062038 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082F01LogDown = N3.frac (381267031019) (549755813888) := by simp only [q11EdgeS005G016082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (762534062038 : Int) * 549755813888 = (381267031019 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082F01LogArgument / pow2z q11EdgeS005G016082F01LogK)) = q11EdgeS005G016082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082F01LogUp_exact : rup (q11EdgeS005G016082F01LogArgument / pow2z q11EdgeS005G016082F01LogK) = q11EdgeS005G016082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G016082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G016082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F01LogArgument = N3.frac (156843968412437301366441839573306067658441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226156149083883724436681715909888200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (156843968412437301366441839573306067658441 : Int) * 1 * (226156149083883724436681715909888200000000 : Int) = (156843968412437301366441839573306067658441 : Int) * 28269518635485465554585214488736025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F01LogArgument / pow2z q11EdgeS005G016082F01LogK) = N3.frac (156843968412437301366441839573306067658441) (226156149083883724436681715909888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (226156149083883724436681715909888200000000 : Nat) := by decide +kernel
  have hInt17 : ((762534062039 : Int)-1) * 226156149083883724436681715909888200000000 < (156843968412437301366441839573306067658441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (156843968412437301366441839573306067658441 : Int) * 1099511627776 ≤ (762534062039 : Int) * 226156149083883724436681715909888200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082F01LogArgument / pow2z q11EdgeS005G016082F01LogK)) = N3.frac (762534062039) 1099511627776 := root129_rup_cert (762534062039 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082F01LogUp = N3.frac (762534062039) (1099511627776) := by simp only [q11EdgeS005G016082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (762534062039 : Int) * 1099511627776 = (762534062039 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082F01LogArgument / pow2z q11EdgeS005G016082F01LogK)) = q11EdgeS005G016082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082F01LogY_exact : logCoordinate q11EdgeS005G016082F01LogDown = q11EdgeS005G016082F01LogY := by
  have hBridge1 : q11EdgeS005G016082F01LogDown = N3.frac (381267031019) (549755813888) := by simp only [q11EdgeS005G016082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((381267031019 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-168488782869 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082F01LogDown - (1 : Rat)) = N3.frac (-168488782869) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((381267031019 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (931022844907 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082F01LogDown + (1 : Rat)) = N3.frac (931022844907) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-168488782869 : Int) * 549755813888 * (931022844907 : Int) = (-168488782869 : Int) * 549755813888 * (931022844907 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082F01LogDown - (1 : Rat)) / (q11EdgeS005G016082F01LogDown + (1 : Rat))) = N3.frac (-168488782869) (931022844907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082F01LogDown = ((q11EdgeS005G016082F01LogDown - (1 : Rat)) / (q11EdgeS005G016082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082F01LogDown = N3.frac (-168488782869) (931022844907) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-168488782869 : Int) * 931022844907 = (-168488782869 : Int) * 931022844907 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082F01LogDown = q11EdgeS005G016082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082F01LogH0 : Rat := ((17317342512670658572845649592918372057187008075735641335473293153854860157496910327743528537218324007751398284786021251588 : Rat) / 17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715)
def q11EdgeS005G016082F01LogH1 : Rat := ((20155934100872328502844964770057052286302793883828194932647675937619797771816928681998305962402979 : Rat) / 59275059654761569660580945903166703482937775944850595160959629481498840190946452524190246969692105)
def q11EdgeS005G016082F01LogH2 : Rat := ((4668337571335954064531747170150920925328874989825220216691311983594548768 : Rat) / 22794499973775507868682766097111393474908621298975649566702072654798570715)
def q11EdgeS005G016082F01LogH3 : Rat := ((771000175516909434582260772011443340277583063925 : Rat) / 5259438611254569931501095041946355752442975016407)
def q11EdgeS005G016082F01LogH4 : Rat := ((890030467700004980460508 : Rat) / 7801231839648513982547841)
def q11EdgeS005G016082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082F01LogP1 : Rat := ((28388469952677027871161 : Rat) / 866803537738723775838649)
def q11EdgeS005G016082F01LogP2 : Rat := ((805905226254046453058699518446872795615487921 : Rat) / 751348373036367133071585005992336536063282145201)
def q11EdgeS005G016082F01LogP3 : Rat := ((22878416300218379550757370888302252318641778329020768233874939746281 : Rat) / 651271427822157367676650459917468384997389179970732844762916361565673449)
def q11EdgeS005G016082F01LogP4 : Rat := ((649483233703585804398078853671742396599421042950062368008367030056245796470843770896902241 : Rat) / 564524377664395901529342341934920985551788342331910430104377423633322287532823357373240447330401)
def q11EdgeS005G016082F01LogP5 : Rat := ((18437835264761757533877711926830594974646722241455641165125080589584097944833776227869491603525709763833760171801 : Rat) / 489331727699249746235143679549204940615003092303583880642108547385204834602170367757884658981502837500650226896968468249)
def q11EdgeS005G016082F01LogP6 : Rat := ((523421932406098046547315912580348448675168413280421653084226803598825559671793294661534294101769039628942092483686968942568260653330961 : Rat) / 424154472697511533806614376446310885117295619364711065741774178705823820103449848370745748640723895168285499136015076590723291770784628903555601)
theorem q11EdgeS005G016082F01LogH6_exact : hsum (q11EdgeS005G016082F01LogY ^ 2) 6 0 = q11EdgeS005G016082F01LogH6 := by
  have hBridge1 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge8 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082F01LogH5_exact : hsum (q11EdgeS005G016082F01LogY ^ 2) 5 1 = q11EdgeS005G016082F01LogH5 := by
  have hBridge1 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge8 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28388469952677027871161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 866803537738723775838649 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH6)) = q11EdgeS005G016082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F01LogY ^ 2) 5 0 q11EdgeS005G016082F01LogH6 q11EdgeS005G016082F01LogH5 q11EdgeS005G016082F01LogH6_exact hBridge32
theorem q11EdgeS005G016082F01LogH4_exact : hsum (q11EdgeS005G016082F01LogY ^ 2) 4 2 = q11EdgeS005G016082F01LogH4 := by
  have hBridge1 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge8 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F01LogH4 = N3.frac (890030467700004980460508) (7801231839648513982547841) := by simp only [q11EdgeS005G016082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28388469952677027871161 : Int) * (1 : Int) * (866803537738723775838649 : Int) = (2580769995697911624651 : Int) * 866803537738723775838649 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH5) = N3.frac (2580769995697911624651) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7801231839648513982547841 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 866803537738723775838649 + (2580769995697911624651 : Int) * 9) * (7801231839648513982547841 : Int) = (890030467700004980460508 : Int) * 9 * 866803537738723775838649 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH5)) = N3.frac (890030467700004980460508) (7801231839648513982547841) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7801231839648513982547841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7801231839648513982547841 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (890030467700004980460508 : Int) * 7801231839648513982547841 = (890030467700004980460508 : Int) * 7801231839648513982547841 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH5)) = q11EdgeS005G016082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F01LogY ^ 2) 4 1 q11EdgeS005G016082F01LogH5 q11EdgeS005G016082F01LogH4 q11EdgeS005G016082F01LogH5_exact hBridge32
theorem q11EdgeS005G016082F01LogH3_exact : hsum (q11EdgeS005G016082F01LogY ^ 2) 3 3 = q11EdgeS005G016082F01LogH3 := by
  have hBridge1 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge8 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F01LogH3 = N3.frac (771000175516909434582260772011443340277583063925) (5259438611254569931501095041946355752442975016407) := by simp only [q11EdgeS005G016082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F01LogH4 = N3.frac (890030467700004980460508) (7801231839648513982547841) := by simp only [q11EdgeS005G016082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7801231839648513982547841 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (751348373036367133071585005992336536063282145201 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28388469952677027871161 : Int) * (890030467700004980460508 : Int) * (751348373036367133071585005992336536063282145201 : Int) = (2807400354363185930096538002729543459185845532 : Int) * 866803537738723775838649 * 7801231839648513982547841 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH4) = N3.frac (2807400354363185930096538002729543459185845532) (751348373036367133071585005992336536063282145201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (751348373036367133071585005992336536063282145201 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5259438611254569931501095041946355752442975016407 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 751348373036367133071585005992336536063282145201 + (2807400354363185930096538002729543459185845532 : Int) * 7) * (5259438611254569931501095041946355752442975016407 : Int) = (771000175516909434582260772011443340277583063925 : Int) * 7 * 751348373036367133071585005992336536063282145201 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH4)) = N3.frac (771000175516909434582260772011443340277583063925) (5259438611254569931501095041946355752442975016407) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5259438611254569931501095041946355752442975016407 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5259438611254569931501095041946355752442975016407 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (771000175516909434582260772011443340277583063925 : Int) * 5259438611254569931501095041946355752442975016407 = (771000175516909434582260772011443340277583063925 : Int) * 5259438611254569931501095041946355752442975016407 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH4)) = q11EdgeS005G016082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F01LogY ^ 2) 3 2 q11EdgeS005G016082F01LogH4 q11EdgeS005G016082F01LogH3 q11EdgeS005G016082F01LogH4_exact hBridge32
theorem q11EdgeS005G016082F01LogH2_exact : hsum (q11EdgeS005G016082F01LogY ^ 2) 2 4 = q11EdgeS005G016082F01LogH2 := by
  have hBridge1 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge8 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F01LogH2 = N3.frac (4668337571335954064531747170150920925328874989825220216691311983594548768) (22794499973775507868682766097111393474908621298975649566702072654798570715) := by simp only [q11EdgeS005G016082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F01LogH3 = N3.frac (771000175516909434582260772011443340277583063925) (5259438611254569931501095041946355752442975016407) := by simp only [q11EdgeS005G016082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5259438611254569931501095041946355752442975016407 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4558899994755101573736553219422278694981724259795129913340414530959714143 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28388469952677027871161 : Int) * (771000175516909434582260772011443340277583063925 : Int) * (4558899994755101573736553219422278694981724259795129913340414530959714143 : Int) = (21887515316170498159038790145728446069430146006018060670179490526966925 : Int) * 866803537738723775838649 * 5259438611254569931501095041946355752442975016407 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH3) = N3.frac (21887515316170498159038790145728446069430146006018060670179490526966925) (4558899994755101573736553219422278694981724259795129913340414530959714143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4558899994755101573736553219422278694981724259795129913340414530959714143 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22794499973775507868682766097111393474908621298975649566702072654798570715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4558899994755101573736553219422278694981724259795129913340414530959714143 + (21887515316170498159038790145728446069430146006018060670179490526966925 : Int) * 5) * (22794499973775507868682766097111393474908621298975649566702072654798570715 : Int) = (4668337571335954064531747170150920925328874989825220216691311983594548768 : Int) * 5 * 4558899994755101573736553219422278694981724259795129913340414530959714143 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH3)) = N3.frac (4668337571335954064531747170150920925328874989825220216691311983594548768) (22794499973775507868682766097111393474908621298975649566702072654798570715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22794499973775507868682766097111393474908621298975649566702072654798570715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22794499973775507868682766097111393474908621298975649566702072654798570715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4668337571335954064531747170150920925328874989825220216691311983594548768 : Int) * 22794499973775507868682766097111393474908621298975649566702072654798570715 = (4668337571335954064531747170150920925328874989825220216691311983594548768 : Int) * 22794499973775507868682766097111393474908621298975649566702072654798570715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH3)) = q11EdgeS005G016082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F01LogY ^ 2) 2 3 q11EdgeS005G016082F01LogH3 q11EdgeS005G016082F01LogH2 q11EdgeS005G016082F01LogH3_exact hBridge32
theorem q11EdgeS005G016082F01LogH1_exact : hsum (q11EdgeS005G016082F01LogY ^ 2) 1 5 = q11EdgeS005G016082F01LogH1 := by
  have hBridge1 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge8 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F01LogH1 = N3.frac (20155934100872328502844964770057052286302793883828194932647675937619797771816928681998305962402979) (59275059654761569660580945903166703482937775944850595160959629481498840190946452524190246969692105) := by simp only [q11EdgeS005G016082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F01LogH2 = N3.frac (4668337571335954064531747170150920925328874989825220216691311983594548768) (22794499973775507868682766097111393474908621298975649566702072654798570715) := by simp only [q11EdgeS005G016082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22794499973775507868682766097111393474908621298975649566702072654798570715 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19758353218253856553526981967722234494312591981616865053653209827166280063648817508063415656564035 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28388469952677027871161 : Int) * (4668337571335954064531747170150920925328874989825220216691311983594548768 : Int) * (19758353218253856553526981967722234494312591981616865053653209827166280063648817508063415656564035 : Int) = (132526960872823983105994267444939263996733967403776626331488703484505902722703724644963435279648 : Int) * 866803537738723775838649 * 22794499973775507868682766097111393474908621298975649566702072654798570715 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH2) = N3.frac (132526960872823983105994267444939263996733967403776626331488703484505902722703724644963435279648) (19758353218253856553526981967722234494312591981616865053653209827166280063648817508063415656564035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19758353218253856553526981967722234494312591981616865053653209827166280063648817508063415656564035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (59275059654761569660580945903166703482937775944850595160959629481498840190946452524190246969692105 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19758353218253856553526981967722234494312591981616865053653209827166280063648817508063415656564035 + (132526960872823983105994267444939263996733967403776626331488703484505902722703724644963435279648 : Int) * 3) * (59275059654761569660580945903166703482937775944850595160959629481498840190946452524190246969692105 : Int) = (20155934100872328502844964770057052286302793883828194932647675937619797771816928681998305962402979 : Int) * 3 * 19758353218253856553526981967722234494312591981616865053653209827166280063648817508063415656564035 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH2)) = N3.frac (20155934100872328502844964770057052286302793883828194932647675937619797771816928681998305962402979) (59275059654761569660580945903166703482937775944850595160959629481498840190946452524190246969692105) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59275059654761569660580945903166703482937775944850595160959629481498840190946452524190246969692105 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59275059654761569660580945903166703482937775944850595160959629481498840190946452524190246969692105 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20155934100872328502844964770057052286302793883828194932647675937619797771816928681998305962402979 : Int) * 59275059654761569660580945903166703482937775944850595160959629481498840190946452524190246969692105 = (20155934100872328502844964770057052286302793883828194932647675937619797771816928681998305962402979 : Int) * 59275059654761569660580945903166703482937775944850595160959629481498840190946452524190246969692105 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH2)) = q11EdgeS005G016082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F01LogY ^ 2) 1 4 q11EdgeS005G016082F01LogH2 q11EdgeS005G016082F01LogH1 q11EdgeS005G016082F01LogH2_exact hBridge32
theorem q11EdgeS005G016082F01LogH0_exact : hsum (q11EdgeS005G016082F01LogY ^ 2) 0 6 = q11EdgeS005G016082F01LogH0 := by
  have hBridge1 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge8 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F01LogH0 = N3.frac (17317342512670658572845649592918372057187008075735641335473293153854860157496910327743528537218324007751398284786021251588) (17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715) := by simp only [q11EdgeS005G016082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F01LogH1 = N3.frac (20155934100872328502844964770057052286302793883828194932647675937619797771816928681998305962402979) (59275059654761569660580945903166703482937775944850595160959629481498840190946452524190246969692105) := by simp only [q11EdgeS005G016082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59275059654761569660580945903166703482937775944850595160959629481498840190946452524190246969692105 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28388469952677027871161 : Int) * (20155934100872328502844964770057052286302793883828194932647675937619797771816928681998305962402979 : Int) * (17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 : Int) = (190732043196917454615620808696199135661899845110205512999493995372690946420947456217565472865724695228640343392124862873 : Int) * 866803537738723775838649 * 59275059654761569660580945903166703482937775944850595160959629481498840190946452524190246969692105 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH1) = N3.frac (190732043196917454615620808696199135661899845110205512999493995372690946420947456217565472865724695228640343392124862873) (17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 + (190732043196917454615620808696199135661899845110205512999493995372690946420947456217565472865724695228640343392124862873 : Int) * 1) * (17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 : Int) = (17317342512670658572845649592918372057187008075735641335473293153854860157496910327743528537218324007751398284786021251588 : Int) * 1 * 17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH1)) = N3.frac (17317342512670658572845649592918372057187008075735641335473293153854860157496910327743528537218324007751398284786021251588) (17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17317342512670658572845649592918372057187008075735641335473293153854860157496910327743528537218324007751398284786021251588 : Int) * 17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 = (17317342512670658572845649592918372057187008075735641335473293153854860157496910327743528537218324007751398284786021251588 : Int) * 17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082F01LogY ^ 2) * q11EdgeS005G016082F01LogH1)) = q11EdgeS005G016082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F01LogY ^ 2) 0 5 q11EdgeS005G016082F01LogH1 q11EdgeS005G016082F01LogH0 q11EdgeS005G016082F01LogH1_exact hBridge32
theorem q11EdgeS005G016082F01LogP0_exact : (q11EdgeS005G016082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082F01LogP0 := by
  have hBridge1 : q11EdgeS005G016082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082F01LogP1_exact : (q11EdgeS005G016082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082F01LogP1 := by
  have hBridge1 : q11EdgeS005G016082F01LogP1 = N3.frac (28388469952677027871161) (866803537738723775838649) := by simp only [q11EdgeS005G016082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge10 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (28388469952677027871161 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 1 * 866803537738723775838649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F01LogP0 * (q11EdgeS005G016082F01LogY ^ 2)) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28388469952677027871161 : Int) * 866803537738723775838649 = (28388469952677027871161 : Int) * 866803537738723775838649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F01LogP0 * (q11EdgeS005G016082F01LogY ^ 2)) = q11EdgeS005G016082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F01LogY ^ 2) 0 q11EdgeS005G016082F01LogP0 q11EdgeS005G016082F01LogP1 q11EdgeS005G016082F01LogP0_exact hBridge19
theorem q11EdgeS005G016082F01LogP2_exact : (q11EdgeS005G016082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082F01LogP2 := by
  have hBridge1 : q11EdgeS005G016082F01LogP2 = N3.frac (805905226254046453058699518446872795615487921) (751348373036367133071585005992336536063282145201) := by simp only [q11EdgeS005G016082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F01LogP1 = N3.frac (28388469952677027871161) (866803537738723775838649) := by simp only [q11EdgeS005G016082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge10 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge9.trans hBridge8
  have hInt11 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (751348373036367133071585005992336536063282145201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28388469952677027871161 : Int) * (28388469952677027871161 : Int) * (751348373036367133071585005992336536063282145201 : Int) = (805905226254046453058699518446872795615487921 : Int) * 866803537738723775838649 * 866803537738723775838649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F01LogP1 * (q11EdgeS005G016082F01LogY ^ 2)) = N3.frac (805905226254046453058699518446872795615487921) (751348373036367133071585005992336536063282145201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (751348373036367133071585005992336536063282145201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (751348373036367133071585005992336536063282145201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (805905226254046453058699518446872795615487921 : Int) * 751348373036367133071585005992336536063282145201 = (805905226254046453058699518446872795615487921 : Int) * 751348373036367133071585005992336536063282145201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F01LogP1 * (q11EdgeS005G016082F01LogY ^ 2)) = q11EdgeS005G016082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F01LogY ^ 2) 1 q11EdgeS005G016082F01LogP1 q11EdgeS005G016082F01LogP2 q11EdgeS005G016082F01LogP1_exact hBridge19
theorem q11EdgeS005G016082F01LogP3_exact : (q11EdgeS005G016082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082F01LogP3 := by
  have hBridge1 : q11EdgeS005G016082F01LogP3 = N3.frac (22878416300218379550757370888302252318641778329020768233874939746281) (651271427822157367676650459917468384997389179970732844762916361565673449) := by simp only [q11EdgeS005G016082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F01LogP2 = N3.frac (805905226254046453058699518446872795615487921) (751348373036367133071585005992336536063282145201) := by simp only [q11EdgeS005G016082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge10 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge9.trans hBridge8
  have hInt11 : (751348373036367133071585005992336536063282145201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (651271427822157367676650459917468384997389179970732844762916361565673449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (805905226254046453058699518446872795615487921 : Int) * (28388469952677027871161 : Int) * (651271427822157367676650459917468384997389179970732844762916361565673449 : Int) = (22878416300218379550757370888302252318641778329020768233874939746281 : Int) * 751348373036367133071585005992336536063282145201 * 866803537738723775838649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F01LogP2 * (q11EdgeS005G016082F01LogY ^ 2)) = N3.frac (22878416300218379550757370888302252318641778329020768233874939746281) (651271427822157367676650459917468384997389179970732844762916361565673449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (651271427822157367676650459917468384997389179970732844762916361565673449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (651271427822157367676650459917468384997389179970732844762916361565673449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22878416300218379550757370888302252318641778329020768233874939746281 : Int) * 651271427822157367676650459917468384997389179970732844762916361565673449 = (22878416300218379550757370888302252318641778329020768233874939746281 : Int) * 651271427822157367676650459917468384997389179970732844762916361565673449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F01LogP2 * (q11EdgeS005G016082F01LogY ^ 2)) = q11EdgeS005G016082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F01LogY ^ 2) 2 q11EdgeS005G016082F01LogP2 q11EdgeS005G016082F01LogP3 q11EdgeS005G016082F01LogP2_exact hBridge19
theorem q11EdgeS005G016082F01LogP4_exact : (q11EdgeS005G016082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082F01LogP4 := by
  have hBridge1 : q11EdgeS005G016082F01LogP4 = N3.frac (649483233703585804398078853671742396599421042950062368008367030056245796470843770896902241) (564524377664395901529342341934920985551788342331910430104377423633322287532823357373240447330401) := by simp only [q11EdgeS005G016082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F01LogP3 = N3.frac (22878416300218379550757370888302252318641778329020768233874939746281) (651271427822157367676650459917468384997389179970732844762916361565673449) := by simp only [q11EdgeS005G016082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge10 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge9.trans hBridge8
  have hInt11 : (651271427822157367676650459917468384997389179970732844762916361565673449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (564524377664395901529342341934920985551788342331910430104377423633322287532823357373240447330401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22878416300218379550757370888302252318641778329020768233874939746281 : Int) * (28388469952677027871161 : Int) * (564524377664395901529342341934920985551788342331910430104377423633322287532823357373240447330401 : Int) = (649483233703585804398078853671742396599421042950062368008367030056245796470843770896902241 : Int) * 651271427822157367676650459917468384997389179970732844762916361565673449 * 866803537738723775838649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F01LogP3 * (q11EdgeS005G016082F01LogY ^ 2)) = N3.frac (649483233703585804398078853671742396599421042950062368008367030056245796470843770896902241) (564524377664395901529342341934920985551788342331910430104377423633322287532823357373240447330401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (564524377664395901529342341934920985551788342331910430104377423633322287532823357373240447330401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (564524377664395901529342341934920985551788342331910430104377423633322287532823357373240447330401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (649483233703585804398078853671742396599421042950062368008367030056245796470843770896902241 : Int) * 564524377664395901529342341934920985551788342331910430104377423633322287532823357373240447330401 = (649483233703585804398078853671742396599421042950062368008367030056245796470843770896902241 : Int) * 564524377664395901529342341934920985551788342331910430104377423633322287532823357373240447330401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F01LogP3 * (q11EdgeS005G016082F01LogY ^ 2)) = q11EdgeS005G016082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F01LogY ^ 2) 3 q11EdgeS005G016082F01LogP3 q11EdgeS005G016082F01LogP4 q11EdgeS005G016082F01LogP3_exact hBridge19
theorem q11EdgeS005G016082F01LogP5_exact : (q11EdgeS005G016082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082F01LogP5 := by
  have hBridge1 : q11EdgeS005G016082F01LogP5 = N3.frac (18437835264761757533877711926830594974646722241455641165125080589584097944833776227869491603525709763833760171801) (489331727699249746235143679549204940615003092303583880642108547385204834602170367757884658981502837500650226896968468249) := by simp only [q11EdgeS005G016082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F01LogP4 = N3.frac (649483233703585804398078853671742396599421042950062368008367030056245796470843770896902241) (564524377664395901529342341934920985551788342331910430104377423633322287532823357373240447330401) := by simp only [q11EdgeS005G016082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge10 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge9.trans hBridge8
  have hInt11 : (564524377664395901529342341934920985551788342331910430104377423633322287532823357373240447330401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (489331727699249746235143679549204940615003092303583880642108547385204834602170367757884658981502837500650226896968468249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (649483233703585804398078853671742396599421042950062368008367030056245796470843770896902241 : Int) * (28388469952677027871161 : Int) * (489331727699249746235143679549204940615003092303583880642108547385204834602170367757884658981502837500650226896968468249 : Int) = (18437835264761757533877711926830594974646722241455641165125080589584097944833776227869491603525709763833760171801 : Int) * 564524377664395901529342341934920985551788342331910430104377423633322287532823357373240447330401 * 866803537738723775838649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F01LogP4 * (q11EdgeS005G016082F01LogY ^ 2)) = N3.frac (18437835264761757533877711926830594974646722241455641165125080589584097944833776227869491603525709763833760171801) (489331727699249746235143679549204940615003092303583880642108547385204834602170367757884658981502837500650226896968468249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (489331727699249746235143679549204940615003092303583880642108547385204834602170367757884658981502837500650226896968468249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (489331727699249746235143679549204940615003092303583880642108547385204834602170367757884658981502837500650226896968468249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18437835264761757533877711926830594974646722241455641165125080589584097944833776227869491603525709763833760171801 : Int) * 489331727699249746235143679549204940615003092303583880642108547385204834602170367757884658981502837500650226896968468249 = (18437835264761757533877711926830594974646722241455641165125080589584097944833776227869491603525709763833760171801 : Int) * 489331727699249746235143679549204940615003092303583880642108547385204834602170367757884658981502837500650226896968468249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F01LogP4 * (q11EdgeS005G016082F01LogY ^ 2)) = q11EdgeS005G016082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F01LogY ^ 2) 4 q11EdgeS005G016082F01LogP4 q11EdgeS005G016082F01LogP5 q11EdgeS005G016082F01LogP4_exact hBridge19
theorem q11EdgeS005G016082F01LogP6_exact : (q11EdgeS005G016082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082F01LogP6 := by
  have hBridge1 : q11EdgeS005G016082F01LogP6 = N3.frac (523421932406098046547315912580348448675168413280421653084226803598825559671793294661534294101769039628942092483686968942568260653330961) (424154472697511533806614376446310885117295619364711065741774178705823820103449848370745748640723895168285499136015076590723291770784628903555601) := by simp only [q11EdgeS005G016082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F01LogP5 = N3.frac (18437835264761757533877711926830594974646722241455641165125080589584097944833776227869491603525709763833760171801) (489331727699249746235143679549204940615003092303583880642108547385204834602170367757884658981502837500650226896968468249) := by simp only [q11EdgeS005G016082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge10 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge9.trans hBridge8
  have hInt11 : (489331727699249746235143679549204940615003092303583880642108547385204834602170367757884658981502837500650226896968468249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (424154472697511533806614376446310885117295619364711065741774178705823820103449848370745748640723895168285499136015076590723291770784628903555601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18437835264761757533877711926830594974646722241455641165125080589584097944833776227869491603525709763833760171801 : Int) * (28388469952677027871161 : Int) * (424154472697511533806614376446310885117295619364711065741774178705823820103449848370745748640723895168285499136015076590723291770784628903555601 : Int) = (523421932406098046547315912580348448675168413280421653084226803598825559671793294661534294101769039628942092483686968942568260653330961 : Int) * 489331727699249746235143679549204940615003092303583880642108547385204834602170367757884658981502837500650226896968468249 * 866803537738723775838649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F01LogP5 * (q11EdgeS005G016082F01LogY ^ 2)) = N3.frac (523421932406098046547315912580348448675168413280421653084226803598825559671793294661534294101769039628942092483686968942568260653330961) (424154472697511533806614376446310885117295619364711065741774178705823820103449848370745748640723895168285499136015076590723291770784628903555601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (424154472697511533806614376446310885117295619364711065741774178705823820103449848370745748640723895168285499136015076590723291770784628903555601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (424154472697511533806614376446310885117295619364711065741774178705823820103449848370745748640723895168285499136015076590723291770784628903555601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (523421932406098046547315912580348448675168413280421653084226803598825559671793294661534294101769039628942092483686968942568260653330961 : Int) * 424154472697511533806614376446310885117295619364711065741774178705823820103449848370745748640723895168285499136015076590723291770784628903555601 = (523421932406098046547315912580348448675168413280421653084226803598825559671793294661534294101769039628942092483686968942568260653330961 : Int) * 424154472697511533806614376446310885117295619364711065741774178705823820103449848370745748640723895168285499136015076590723291770784628903555601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F01LogP5 * (q11EdgeS005G016082F01LogY ^ 2)) = q11EdgeS005G016082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F01LogY ^ 2) 5 q11EdgeS005G016082F01LogP5 q11EdgeS005G016082F01LogP6 q11EdgeS005G016082F01LogP5_exact hBridge19
def q11EdgeS005G016082F01LogPositive : QI := ⟨((1883977258439 : Rat) / 1099511627776), ((1883977259457 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082F01LogPositive_exact : logPos q11EdgeS005G016082F01LogArgument q11EdgeS005G016082F01LogK = q11EdgeS005G016082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082F01LogArgument q11EdgeS005G016082F01LogK q11EdgeS005G016082F01LogDown q11EdgeS005G016082F01LogUp q11EdgeS005G016082F01LogY q11EdgeS005G016082F01LogH0 q11EdgeS005G016082F01LogP6 q11EdgeS005G016082F01LogPositive
    q11EdgeS005G016082F01LogDown_exact q11EdgeS005G016082F01LogUp_exact q11EdgeS005G016082F01LogY_exact q11EdgeS005G016082F01LogH0_exact q11EdgeS005G016082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F01LogDown = N3.frac (381267031019) (549755813888) := by simp only [q11EdgeS005G016082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082F01LogUp = N3.frac (762534062039) (1099511627776) := by simp only [q11EdgeS005G016082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082F01LogY = N3.frac (-168488782869) (931022844907) := by simp only [q11EdgeS005G016082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082F01LogH0 = N3.frac (17317342512670658572845649592918372057187008075735641335473293153854860157496910327743528537218324007751398284786021251588) (17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715) := by simp only [q11EdgeS005G016082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082F01LogP6 = N3.frac (523421932406098046547315912580348448675168413280421653084226803598825559671793294661534294101769039628942092483686968942568260653330961) (424154472697511533806614376446310885117295619364711065741774178705823820103449848370745748640723895168285499136015076590723291770784628903555601) := by simp only [q11EdgeS005G016082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (381267031019 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (931022844907 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-168488782869 : Int) * 1 < (0 : Int) * 931022844907 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G016082F01LogY) = N3.frac (168488782869) (931022844907) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-168488782869) (931022844907))
  have hInt18 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-168488782869 : Int) * (17317342512670658572845649592918372057187008075735641335473293153854860157496910327743528537218324007751398284786021251588 : Int) * (15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505 : Int) = (-2917777962485469473587424073712481829584338654600371980417020877548235743416856066749543006427283378990115218536450960785230153445972 : Int) * 931022844907 * 17126610469473741118230028784222172921525108230625435822473799158482169211075962871525963064352599312522757941393896388715 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogH0) = N3.frac (-2917777962485469473587424073712481829584338654600371980417020877548235743416856066749543006427283378990115218536450960785230153445972) (15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2917777962485469473587424073712481829584338654600371980417020877548235743416856066749543006427283378990115218536450960785230153445972 : Int) * (15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505 : Int) = (-5835555924970938947174848147424963659168677309200743960834041755096471486833712133499086012854566757980230437072901921570460306891944 : Int) * 1 * 15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogH0)) = N3.frac (-5835555924970938947174848147424963659168677309200743960834041755096471486833712133499086012854566757980230437072901921570460306891944) (15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (424154472697511533806614376446310885117295619364711065741774178705823820103449848370745748640723895168285499136015076590723291770784628903555601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (394897503850865646664079223932930213006865813931061896428970502092249512441840456875329485772662289115471596927207247150738697589263726949374595770674174107 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (168488782869 : Int) * (523421932406098046547315912580348448675168413280421653084226803598825559671793294661534294101769039628942092483686968942568260653330961 : Int) * (394897503850865646664079223932930213006865813931061896428970502092249512441840456875329485772662289115471596927207247150738697589263726949374595770674174107 : Int) = (88190724318043448496235765929498915285191441497212219915274334080312427506948183328077388525310151106827480548658450634729130200430076369524107109 : Int) * 931022844907 * 424154472697511533806614376446310885117295619364711065741774178705823820103449848370745748640723895168285499136015076590723291770784628903555601 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G016082F01LogY) * q11EdgeS005G016082F01LogP6) = N3.frac (88190724318043448496235765929498915285191441497212219915274334080312427506948183328077388525310151106827480548658450634729130200430076369524107109) (394897503850865646664079223932930213006865813931061896428970502092249512441840456875329485772662289115471596927207247150738697589263726949374595770674174107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (931022844907 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-168488782869 : Int) * (-168488782869 : Int) * (866803537738723775838649 : Int) = (28388469952677027871161 : Int) * 931022844907 * 931022844907 := by decide +kernel
  have hBridge37 : (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) = N3.frac (28388469952677027871161) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G016082F01LogY ^ 2) = (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogY) := pow_two q11EdgeS005G016082F01LogY
  have hBridge39 : (q11EdgeS005G016082F01LogY ^ 2) = N3.frac (28388469952677027871161) (866803537738723775838649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 866803537738723775838649 - (28388469952677027871161 : Int) * 1) * (866803537738723775838649 : Int) = (838415067786046747967488 : Int) * 1 * 866803537738723775838649 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G016082F01LogY ^ 2)) = N3.frac (838415067786046747967488) (866803537738723775838649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (394897503850865646664079223932930213006865813931061896428970502092249512441840456875329485772662289115471596927207247150738697589263726949374595770674174107 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (866803537738723775838649 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (381964312609280525573088450879563524661734738204454496422038618090959043714309870638565789983036060246274804373109226349038428572740731658601156119713808384 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (838415067786046747967488 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (88190724318043448496235765929498915285191441497212219915274334080312427506948183328077388525310151106827480548658450634729130200430076369524107109 : Int) * 866803537738723775838649 * (381964312609280525573088450879563524661734738204454496422038618090959043714309870638565789983036060246274804373109226349038428572740731658601156119713808384 : Int) = (88190724318043448496235765929498915285191441497212219915274334080312427506948183328077388525310151106827480548658450634729130200430076369524107109 : Int) * 394897503850865646664079223932930213006865813931061896428970502092249512441840456875329485772662289115471596927207247150738697589263726949374595770674174107 * (838415067786046747967488 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G016082F01LogY) * q11EdgeS005G016082F01LogP6) / ((1 : Rat) - (q11EdgeS005G016082F01LogY ^ 2))) = N3.frac (88190724318043448496235765929498915285191441497212219915274334080312427506948183328077388525310151106827480548658450634729130200430076369524107109) (381964312609280525573088450879563524661734738204454496422038618090959043714309870638565789983036060246274804373109226349038428572740731658601156119713808384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (381964312609280525573088450879563524661734738204454496422038618090959043714309870638565789983036060246274804373109226349038428572740731658601156119713808384 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (190982156304640262786544225439781762330867369102227248211019309045479521857154935319282894991518030123137402186554613174519214286370365829300578059856904192 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (88190724318043448496235765929498915285191441497212219915274334080312427506948183328077388525310151106827480548658450634729130200430076369524107109 : Int) * (190982156304640262786544225439781762330867369102227248211019309045479521857154935319282894991518030123137402186554613174519214286370365829300578059856904192 : Int) = (88190724318043448496235765929498915285191441497212219915274334080312427506948183328077388525310151106827480548658450634729130200430076369524107109 : Int) * 1 * 381964312609280525573088450879563524661734738204454496422038618090959043714309870638565789983036060246274804373109226349038428572740731658601156119713808384 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G016082F01LogY) * q11EdgeS005G016082F01LogP6) / ((1 : Rat) - (q11EdgeS005G016082F01LogY ^ 2)))) = N3.frac (88190724318043448496235765929498915285191441497212219915274334080312427506948183328077388525310151106827480548658450634729130200430076369524107109) (190982156304640262786544225439781762330867369102227248211019309045479521857154935319282894991518030123137402186554613174519214286370365829300578059856904192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G016082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G016082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G016082F01LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G016082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((762534062039 : Int) * 549755813888 - (381267031019 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G016082F01LogUp - q11EdgeS005G016082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (762534062038 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (381267031019 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (762534062038 : Int) = (1 : Int) * 1099511627776 * (381267031019 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082F01LogUp - q11EdgeS005G016082F01LogDown) / q11EdgeS005G016082F01LogDown) = N3.frac (1) (762534062038) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (190982156304640262786544225439781762330867369102227248211019309045479521857154935319282894991518030123137402186554613174519214286370365829300578059856904192 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (136415825931885901990388732456986973093476692215876605865013792175342515612253525228059210708227164373669572990396152267513724490264547020928984328469217280 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-5835555924970938947174848147424963659168677309200743960834041755096471486833712133499086012854566757980230437072901921570460306891944 : Int) * 190982156304640262786544225439781762330867369102227248211019309045479521857154935319282894991518030123137402186554613174519214286370365829300578059856904192 - (88190724318043448496235765929498915285191441497212219915274334080312427506948183328077388525310151106827480548658450634729130200430076369524107109 : Int) * 15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505) * (136415825931885901990388732456986973093476692215876605865013792175342515612253525228059210708227164373669572990396152267513724490264547020928984328469217280 : Int) = (-49924673699766604184871062496686820463939432814254705439276705315986861432186773211340711583640841009305860986338525467146303165897817289507643969052332799 : Int) * 15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505 * 190982156304640262786544225439781762330867369102227248211019309045479521857154935319282894991518030123137402186554613174519214286370365829300578059856904192 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082F01LogY) * q11EdgeS005G016082F01LogP6) / ((1 : Rat) - (q11EdgeS005G016082F01LogY ^ 2))))) = N3.frac (-49924673699766604184871062496686820463939432814254705439276705315986861432186773211340711583640841009305860986338525467146303165897817289507643969052332799) (136415825931885901990388732456986973093476692215876605865013792175342515612253525228059210708227164373669572990396152267513724490264547020928984328469217280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G016082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (136415825931885901990388732456986973093476692215876605865013792175342515612253525228059210708227164373669572990396152267513724490264547020928984328469217280 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (13009626954258527945555566068361947354648274633014355265141848771604777871346809885793610640356747090689618395843138911010143708254294111340425904128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-49924673699766604184871062496686820463939432814254705439276705315986861432186773211340711583640841009305860986338525467146303165897817289507643969052332799 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 136415825931885901990388732456986973093476692215876605865013792175342515612253525228059210708227164373669572990396152267513724490264547020928984328469217280) * (13009626954258527945555566068361947354648274633014355265141848771604777871346809885793610640356747090689618395843138911010143708254294111340425904128000000000000000000000 : Int) = (22291570824199901250527223567138978909751158511956113488381453618934444774991591971082586754234641555495825682847026708752045289210439989669909724334129270370724744360753 : Int) * 136415825931885901990388732456986973093476692215876605865013792175342515612253525228059210708227164373669572990396152267513724490264547020928984328469217280 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082F01LogY) * q11EdgeS005G016082F01LogP6) / ((1 : Rat) - (q11EdgeS005G016082F01LogY ^ 2))))) + ((q11EdgeS005G016082F01LogK : Rat) * L2.lo)) = N3.frac (22291570824199901250527223567138978909751158511956113488381453618934444774991591971082586754234641555495825682847026708752045289210439989669909724334129270370724744360753) (13009626954258527945555566068361947354648274633014355265141848771604777871346809885793610640356747090689618395843138911010143708254294111340425904128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (190982156304640262786544225439781762330867369102227248211019309045479521857154935319282894991518030123137402186554613174519214286370365829300578059856904192 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (954910781523201313932721127198908811654336845511136241055096545227397609285774676596414474957590150615687010932773065872596071431851829146502890299284520960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-5835555924970938947174848147424963659168677309200743960834041755096471486833712133499086012854566757980230437072901921570460306891944 : Int) * 190982156304640262786544225439781762330867369102227248211019309045479521857154935319282894991518030123137402186554613174519214286370365829300578059856904192 + (88190724318043448496235765929498915285191441497212219915274334080312427506948183328077388525310151106827480548658450634729130200430076369524107109 : Int) * 15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505) * (954910781523201313932721127198908811654336845511136241055096545227397609285774676596414474957590150615687010932773065872596071431851829146502890299284520960 : Int) = (-349472715016458986113662952514450083952586876847868523102814738059164689222183137409903147804712001812039515836094872783439615813993419022252744088125258503 : Int) * 15945265602903453335026944839123025868547605922107974323356305898998611738928506727132407076486560530105190489778272192907032830024505 * 190982156304640262786544225439781762330867369102227248211019309045479521857154935319282894991518030123137402186554613174519214286370365829300578059856904192 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F01LogY) * q11EdgeS005G016082F01LogP6) / ((1 : Rat) - (q11EdgeS005G016082F01LogY ^ 2))))) = N3.frac (-349472715016458986113662952514450083952586876847868523102814738059164689222183137409903147804712001812039515836094872783439615813993419022252744088125258503) (954910781523201313932721127198908811654336845511136241055096545227397609285774676596414474957590150615687010932773065872596071431851829146502890299284520960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (954910781523201313932721127198908811654336845511136241055096545227397609285774676596414474957590150615687010932773065872596071431851829146502890299284520960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (762534062038 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (954910781523201313932721127198908811654336845511136241055096545227397609285774676596414474957590150615687010932773065872596071431851829146502890299284520960 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-349472715016458986113662952514450083952586876847868523102814738059164689222183137409903147804712001812039515836094872783439615813993419022252744088125258503 : Int) * 762534062038 + (1 : Int) * 954910781523201313932721127198908811654336845511136241055096545227397609285774676596414474957590150615687010932773065872596071431851829146502890299284520960) * (954910781523201313932721127198908811654336845511136241055096545227397609285774676596414474957590150615687010932773065872596071431851829146502890299284520960 : Int) = (-349472715015206700046636592656723860238523711089222142075074401179628724645422983506943611777737836157086030157277479108587997046269132683082850129659640583 : Int) * 954910781523201313932721127198908811654336845511136241055096545227397609285774676596414474957590150615687010932773065872596071431851829146502890299284520960 * 762534062038 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F01LogY) * q11EdgeS005G016082F01LogP6) / ((1 : Rat) - (q11EdgeS005G016082F01LogY ^ 2))))) + ((q11EdgeS005G016082F01LogUp - q11EdgeS005G016082F01LogDown) / q11EdgeS005G016082F01LogDown)) = N3.frac (-349472715015206700046636592656723860238523711089222142075074401179628724645422983506943611777737836157086030157277479108587997046269132683082850129659640583) (954910781523201313932721127198908811654336845511136241055096545227397609285774676596414474957590150615687010932773065872596071431851829146502890299284520960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G016082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (954910781523201313932721127198908811654336845511136241055096545227397609285774676596414474957590150615687010932773065872596071431851829146502890299284520960 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (91067388679809695618888962478533631482537922431100486855992941401233445099427669200555274482497229634827328770901972377071005957780058779382981328896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-349472715015206700046636592656723860238523711089222142075074401179628724645422983506943611777737836157086030157277479108587997046269132683082850129659640583 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 954910781523201313932721127198908811654336845511136241055096545227397609285774676596414474957590150615687010932773065872596071431851829146502890299284520960) * (91067388679809695618888962478533631482537922431100486855992941401233445099427669200555274482497229634827328770901972377071005957780058779382981328896000000000000000000000 : Int) = (156040995853623964787237544603747942295058883394285209506830265451789762459732109698773973114413206119206962962832950695441256621394419681897784615062629686738703111543209 : Int) * 954910781523201313932721127198908811654336845511136241055096545227397609285774676596414474957590150615687010932773065872596071431851829146502890299284520960 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F01LogY) * q11EdgeS005G016082F01LogP6) / ((1 : Rat) - (q11EdgeS005G016082F01LogY ^ 2))))) + ((q11EdgeS005G016082F01LogUp - q11EdgeS005G016082F01LogDown) / q11EdgeS005G016082F01LogDown)) + ((q11EdgeS005G016082F01LogK : Rat) * L2.hi)) = N3.frac (156040995853623964787237544603747942295058883394285209506830265451789762459732109698773973114413206119206962962832950695441256621394419681897784615062629686738703111543209) (91067388679809695618888962478533631482537922431100486855992941401233445099427669200555274482497229634827328770901972377071005957780058779382981328896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13009626954258527945555566068361947354648274633014355265141848771604777871346809885793610640356747090689618395843138911010143708254294111340425904128000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1883977258439 : Int) * 13009626954258527945555566068361947354648274633014355265141848771604777871346809885793610640356747090689618395843138911010143708254294111340425904128000000000000000000000 ≤ (22291570824199901250527223567138978909751158511956113488381453618934444774991591971082586754234641555495825682847026708752045289210439989669909724334129270370724744360753 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (22291570824199901250527223567138978909751158511956113488381453618934444774991591971082586754234641555495825682847026708752045289210439989669909724334129270370724744360753 : Int) * 1099511627776 < ((1883977258439 : Int)+1) * 13009626954258527945555566068361947354648274633014355265141848771604777871346809885793610640356747090689618395843138911010143708254294111340425904128000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082F01LogY) * q11EdgeS005G016082F01LogP6) / ((1 : Rat) - (q11EdgeS005G016082F01LogY ^ 2))))) + ((q11EdgeS005G016082F01LogK : Rat) * L2.lo))) = N3.frac (1883977258439) 1099511627776 := root129_rdn_cert (1883977258439 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (91067388679809695618888962478533631482537922431100486855992941401233445099427669200555274482497229634827328770901972377071005957780058779382981328896000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1883977259457 : Int)-1) * 91067388679809695618888962478533631482537922431100486855992941401233445099427669200555274482497229634827328770901972377071005957780058779382981328896000000000000000000000 < (156040995853623964787237544603747942295058883394285209506830265451789762459732109698773973114413206119206962962832950695441256621394419681897784615062629686738703111543209 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (156040995853623964787237544603747942295058883394285209506830265451789762459732109698773973114413206119206962962832950695441256621394419681897784615062629686738703111543209 : Int) * 1099511627776 ≤ (1883977259457 : Int) * 91067388679809695618888962478533631482537922431100486855992941401233445099427669200555274482497229634827328770901972377071005957780058779382981328896000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F01LogY) * q11EdgeS005G016082F01LogP6) / ((1 : Rat) - (q11EdgeS005G016082F01LogY ^ 2))))) + ((q11EdgeS005G016082F01LogUp - q11EdgeS005G016082F01LogDown) / q11EdgeS005G016082F01LogDown)) + ((q11EdgeS005G016082F01LogK : Rat) * L2.hi))) = N3.frac (1883977259457) 1099511627776 := root129_rup_cert (1883977259457 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G016082F01LogPositive.lo = N3.frac (1883977258439) (1099511627776) := by simp only [q11EdgeS005G016082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G016082F01LogPositive.hi = N3.frac (1883977259457) (1099511627776) := by simp only [q11EdgeS005G016082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1883977258439 : Int) * 1099511627776 = (1883977258439 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082F01LogY) * q11EdgeS005G016082F01LogP6) / ((1 : Rat) - (q11EdgeS005G016082F01LogY ^ 2))))) + ((q11EdgeS005G016082F01LogK : Rat) * L2.lo))) = q11EdgeS005G016082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1883977259457 : Int) * 1099511627776 = (1883977259457 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G016082F01LogY * q11EdgeS005G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F01LogY) * q11EdgeS005G016082F01LogP6) / ((1 : Rat) - (q11EdgeS005G016082F01LogY ^ 2))))) + ((q11EdgeS005G016082F01LogUp - q11EdgeS005G016082F01LogDown) / q11EdgeS005G016082F01LogDown)) + ((q11EdgeS005G016082F01LogK : Rat) * L2.hi))) = q11EdgeS005G016082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G016082F01LogValue : QI := ⟨((1883977258439 : Rat) / 1099511627776), ((1883977259457 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082F01LogValue_exact : logI q11EdgeS005G016082F01LogArgument = q11EdgeS005G016082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082F01LogArgument q11EdgeS005G016082F01LogK q11EdgeS005G016082F01LogPositive q11EdgeS005G016082F01LogValue q11EdgeS005G016082F01LogK_exact q11EdgeS005G016082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F01LogArgument = N3.frac (156843968412437301366441839573306067658441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28269518635485465554585214488736025000000 < (156843968412437301366441839573306067658441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082F01LogPositive.lo = N3.frac (1883977258439) (1099511627776) := by simp only [q11EdgeS005G016082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082F01LogPositive.hi = N3.frac (1883977259457) (1099511627776) := by simp only [q11EdgeS005G016082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082F01LogValue.lo = N3.frac (1883977258439) (1099511627776) := by simp only [q11EdgeS005G016082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082F01LogValue.hi = N3.frac (1883977259457) (1099511627776) := by simp only [q11EdgeS005G016082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1883977258439 : Int) * 1099511627776 = (1883977258439 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082F01LogPositive.lo = q11EdgeS005G016082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1883977259457 : Int) * 1099511627776 = (1883977259457 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082F01LogPositive.hi = q11EdgeS005G016082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082F01AtanMagnitude : Rat := ((354779186612091307229 : Rat) / 175999139655000000000)
def q11EdgeS005G016082F01AtanReduced : Rat := ((175999139655000000000 : Rat) / 354779186612091307229)
def q11EdgeS005G016082F01AtanRatio : Rat := ((-2780907302091307229 : Rat) / 885557512879182614458)
def q11EdgeS005G016082F01AtanDown : Rat := ((-1726392623 : Rat) / 549755813888)
def q11EdgeS005G016082F01AtanUp : Rat := ((-3452785245 : Rat) / 1099511627776)
def q11EdgeS005G016082F01AtanIndex : Nat := 2
theorem q11EdgeS005G016082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082F01AtanArgument = q11EdgeS005G016082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082F01AtanArgument = N3.frac (354779186612091307229) (175999139655000000000) := by simp only [q11EdgeS005G016082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 175999139655000000000 ≤ (354779186612091307229 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G016082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082F01AtanMagnitude = N3.frac (354779186612091307229) (175999139655000000000) := by simp only [q11EdgeS005G016082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (354779186612091307229 : Int) * 175999139655000000000 = (354779186612091307229 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082F01AtanArgument = q11EdgeS005G016082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082F01AtanMagnitude = q11EdgeS005G016082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G016082F01AtanMagnitude = N3.frac (354779186612091307229) (175999139655000000000) := by simp only [q11EdgeS005G016082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 175999139655000000000 < (354779186612091307229 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G016082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (354779186612091307229 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (354779186612091307229 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 175999139655000000000 * (354779186612091307229 : Int) = (175999139655000000000 : Int) * 1 * (354779186612091307229 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G016082F01AtanMagnitude) = N3.frac (175999139655000000000) (354779186612091307229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G016082F01AtanReduced = N3.frac (175999139655000000000) (354779186612091307229) := by simp only [q11EdgeS005G016082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (354779186612091307229 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (354779186612091307229 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (175999139655000000000 : Int) * 354779186612091307229 = (175999139655000000000 : Int) * 354779186612091307229 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G016082F01AtanMagnitude) = q11EdgeS005G016082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G016082F01AtanIndex_exact : atIdx q11EdgeS005G016082F01AtanReduced = q11EdgeS005G016082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G016082F01AtanReduced = N3.frac (175999139655000000000) (354779186612091307229) := by simp only [q11EdgeS005G016082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (354779186612091307229 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 354779186612091307229 ≤ (175999139655000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (354779186612091307229 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 354779186612091307229 ≤ (175999139655000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (354779186612091307229 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (175999139655000000000 : Int) * 8 < (5 : Int) * 354779186612091307229 := by decide +kernel
  have hBridge37 : q11EdgeS005G016082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G016082F01AtanIndex]
theorem q11EdgeS005G016082F01AtanRatio_exact : (q11EdgeS005G016082F01AtanReduced - (q11EdgeS005G016082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082F01AtanReduced * ((q11EdgeS005G016082F01AtanIndex : Rat) / 4)) = q11EdgeS005G016082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G016082F01AtanReduced = N3.frac (175999139655000000000) (354779186612091307229) := by simp only [q11EdgeS005G016082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G016082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G016082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G016082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (354779186612091307229 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (709558373224182614458 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((175999139655000000000 : Int) * 2 - (1 : Int) * 354779186612091307229) * (709558373224182614458 : Int) = (-2780907302091307229 : Int) * 354779186612091307229 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082F01AtanReduced - ((q11EdgeS005G016082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2780907302091307229) (709558373224182614458) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (354779186612091307229 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (354779186612091307229 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (175999139655000000000 : Int) * (1 : Int) * (354779186612091307229 : Int) = (87999569827500000000 : Int) * 354779186612091307229 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F01AtanReduced * ((q11EdgeS005G016082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (87999569827500000000) (354779186612091307229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (354779186612091307229 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (354779186612091307229 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 354779186612091307229 + (87999569827500000000 : Int) * 1) * (354779186612091307229 : Int) = (442778756439591307229 : Int) * 1 * 354779186612091307229 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082F01AtanReduced * ((q11EdgeS005G016082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (442778756439591307229) (354779186612091307229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (709558373224182614458 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (354779186612091307229 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (885557512879182614458 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (442778756439591307229 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2780907302091307229 : Int) * 354779186612091307229 * (885557512879182614458 : Int) = (-2780907302091307229 : Int) * 709558373224182614458 * (442778756439591307229 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082F01AtanReduced - ((q11EdgeS005G016082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082F01AtanReduced * ((q11EdgeS005G016082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2780907302091307229) (885557512879182614458) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082F01AtanRatio = N3.frac (-2780907302091307229) (885557512879182614458) := by simp only [q11EdgeS005G016082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (885557512879182614458 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (885557512879182614458 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2780907302091307229 : Int) * 885557512879182614458 = (-2780907302091307229 : Int) * 885557512879182614458 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082F01AtanReduced - ((q11EdgeS005G016082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082F01AtanReduced * ((q11EdgeS005G016082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082F01AtanDown_exact : rdn q11EdgeS005G016082F01AtanRatio = q11EdgeS005G016082F01AtanDown := by
  have hBridge1 : q11EdgeS005G016082F01AtanRatio = N3.frac (-2780907302091307229) (885557512879182614458) := by simp only [q11EdgeS005G016082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (885557512879182614458 : Nat) := by decide +kernel
  have hInt3 : (-3452785246 : Int) * 885557512879182614458 ≤ (-2780907302091307229 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2780907302091307229 : Int) * 1099511627776 < ((-3452785246 : Int)+1) * 885557512879182614458 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082F01AtanRatio) = N3.frac (-3452785246) 1099511627776 := root129_rdn_cert (-3452785246 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-3452785246 : Int) * 549755813888 = (-1726392623 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082F01AtanRatio) = q11EdgeS005G016082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082F01AtanUp_exact : rup q11EdgeS005G016082F01AtanRatio = q11EdgeS005G016082F01AtanUp := by
  have hBridge1 : q11EdgeS005G016082F01AtanRatio = N3.frac (-2780907302091307229) (885557512879182614458) := by simp only [q11EdgeS005G016082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (885557512879182614458 : Nat) := by decide +kernel
  have hInt3 : ((-3452785245 : Int)-1) * 885557512879182614458 < (-2780907302091307229 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2780907302091307229 : Int) * 1099511627776 ≤ (-3452785245 : Int) * 885557512879182614458 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082F01AtanRatio) = N3.frac (-3452785245) 1099511627776 := root129_rup_cert (-3452785245 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082F01AtanUp = N3.frac (-3452785245) (1099511627776) := by simp only [q11EdgeS005G016082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-3452785245 : Int) * 1099511627776 = (-3452785245 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082F01AtanRatio) = q11EdgeS005G016082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082F01AtanH0 : Rat := ((8737760171945315052583459078158020379547520187726821744294056954051064605771332525918561486915183148161470601337697555557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G016082F01AtanH1 : Rat := ((9636915739578045638196360139601296963524158819689439965618475002389349965432522070058213456389307 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G016082F01AtanH2 : Rat := ((19131506113510619449043839307098380224661569932051954368314936619222259237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G016082F01AtanH3 : Rat := ((9042972021473417470861692716844763149758302666495 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G016082F01AtanH4 : Rat := ((3324519180056831491060823 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G016082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082F01AtanP1 : Rat := ((2980431488748820129 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G016082F01AtanP2 : Rat := ((8882971859125508327200375489595576641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G016082F01AtanP3 : Rat := ((26475089042607313295847938967378832389321069666143006689 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G016082F01AtanP4 : Rat := ((78907189050015689758197951796818345699743535036455046256709416433304842881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G016082F01AtanP5 : Rat := ((235177470933322860132832417929101344811614320763530396932907563444576517954527089270475151649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G016082F01AtanP6 : Rat := ((700930339813985824932298175546385927948732331591264713436370535810294642940713361535790881817766442661098742721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G016082F01AtanH6_exact : hsum (-q11EdgeS005G016082F01AtanDown ^ 2) 6 0 = q11EdgeS005G016082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge8 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (-2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082F01AtanH5_exact : hsum (-q11EdgeS005G016082F01AtanDown ^ 2) 5 1 = q11EdgeS005G016082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge8 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (-2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2980431488748820129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH6)) = q11EdgeS005G016082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F01AtanDown ^ 2) 5 0 q11EdgeS005G016082F01AtanH6 q11EdgeS005G016082F01AtanH5 q11EdgeS005G016082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_626fcc442bbaf194 : q11EdgeS005G016082F01AtanH4 = N3.frac (3324519180056831491060823) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanH4_exact : hsum (-q11EdgeS005G016082F01AtanDown ^ 2) 4 2 = q11EdgeS005G016082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge8 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (-2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F01AtanH4 = N3.frac (3324519180056831491060823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_626fcc442bbaf194
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2980431488748820129 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2980431488748820129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH5) = N3.frac (-2980431488748820129) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2980431488748820129 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324519180056831491060823 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH5)) = N3.frac (3324519180056831491060823) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324519180056831491060823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324519180056831491060823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH5)) = q11EdgeS005G016082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F01AtanDown ^ 2) 4 1 q11EdgeS005G016082F01AtanH5 q11EdgeS005G016082F01AtanH4 q11EdgeS005G016082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c5f1f0364b7c29c3 : q11EdgeS005G016082F01AtanH3 = N3.frac (9042972021473417470861692716844763149758302666495) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanH3_exact : hsum (-q11EdgeS005G016082F01AtanDown ^ 2) 3 3 = q11EdgeS005G016082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge8 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (-2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F01AtanH3 = N3.frac (9042972021473417470861692716844763149758302666495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c5f1f0364b7c29c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F01AtanH4 = N3.frac (3324519180056831491060823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_626fcc442bbaf194
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2980431488748820129 : Int) * (3324519180056831491060823 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9908501649190789086740798176862051825706167 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH4) = N3.frac (-9908501649190789086740798176862051825706167) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9908501649190789086740798176862051825706167 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042972021473417470861692716844763149758302666495 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH4)) = N3.frac (9042972021473417470861692716844763149758302666495) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042972021473417470861692716844763149758302666495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042972021473417470861692716844763149758302666495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH4)) = q11EdgeS005G016082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F01AtanDown ^ 2) 3 2 q11EdgeS005G016082F01AtanH4 q11EdgeS005G016082F01AtanH3 q11EdgeS005G016082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a57dbd1f7ea16571 : q11EdgeS005G016082F01AtanH2 = N3.frac (19131506113510619449043839307098380224661569932051954368314936619222259237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanH2_exact : hsum (-q11EdgeS005G016082F01AtanDown ^ 2) 2 4 = q11EdgeS005G016082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge8 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (-2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F01AtanH2 = N3.frac (19131506113510619449043839307098380224661569932051954368314936619222259237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a57dbd1f7ea16571
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F01AtanH3 = N3.frac (9042972021473417470861692716844763149758302666495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c5f1f0364b7c29c3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2980431488748820129 : Int) * (9042972021473417470861692716844763149758302666495 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-26951958564673945060788626706865906580827760871432519116105829877855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH3) = N3.frac (-26951958564673945060788626706865906580827760871432519116105829877855) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-26951958564673945060788626706865906580827760871432519116105829877855 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131506113510619449043839307098380224661569932051954368314936619222259237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH3)) = N3.frac (19131506113510619449043839307098380224661569932051954368314936619222259237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131506113510619449043839307098380224661569932051954368314936619222259237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131506113510619449043839307098380224661569932051954368314936619222259237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH3)) = q11EdgeS005G016082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F01AtanDown ^ 2) 2 3 q11EdgeS005G016082F01AtanH3 q11EdgeS005G016082F01AtanH2 q11EdgeS005G016082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ad1622c22c8c77e4 : q11EdgeS005G016082F01AtanH1 = N3.frac (9636915739578045638196360139601296963524158819689439965618475002389349965432522070058213456389307) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanH1_exact : hsum (-q11EdgeS005G016082F01AtanDown ^ 2) 1 5 = q11EdgeS005G016082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge8 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (-2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F01AtanH1 = N3.frac (9636915739578045638196360139601296963524158819689439965618475002389349965432522070058213456389307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ad1622c22c8c77e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F01AtanH2 = N3.frac (19131506113510619449043839307098380224661569932051954368314936619222259237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a57dbd1f7ea16571
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2980431488748820129 : Int) * (19131506113510619449043839307098380224661569932051954368314936619222259237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-57020143247897609304198780861991031011974536864523791029126652305437991852286490697521781573 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH2) = N3.frac (-57020143247897609304198780861991031011974536864523791029126652305437991852286490697521781573) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-57020143247897609304198780861991031011974536864523791029126652305437991852286490697521781573 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636915739578045638196360139601296963524158819689439965618475002389349965432522070058213456389307 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH2)) = N3.frac (9636915739578045638196360139601296963524158819689439965618475002389349965432522070058213456389307) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636915739578045638196360139601296963524158819689439965618475002389349965432522070058213456389307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636915739578045638196360139601296963524158819689439965618475002389349965432522070058213456389307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH2)) = q11EdgeS005G016082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F01AtanDown ^ 2) 1 4 q11EdgeS005G016082F01AtanH2 q11EdgeS005G016082F01AtanH1 q11EdgeS005G016082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e085ab7514c14324 : q11EdgeS005G016082F01AtanH0 = N3.frac (8737760171945315052583459078158020379547520187726821744294056954051064605771332525918561486915183148161470601337697555557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanH0_exact : hsum (-q11EdgeS005G016082F01AtanDown ^ 2) 0 6 = q11EdgeS005G016082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge8 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (-2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F01AtanH0 = N3.frac (8737760171945315052583459078158020379547520187726821744294056954051064605771332525918561486915183148161470601337697555557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e085ab7514c14324
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F01AtanH1 = N3.frac (9636915739578045638196360139601296963524158819689439965618475002389349965432522070058213456389307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ad1622c22c8c77e4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2980431488748820129 : Int) * (9636915739578045638196360139601296963524158819689439965618475002389349965432522070058213456389307 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-28722167124657531540854449827417866962792891595708790156591274466654275888899268666197768095744343807221792741960603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH1) = N3.frac (-28722167124657531540854449827417866962792891595708790156591274466654275888899268666197768095744343807221792741960603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-28722167124657531540854449827417866962792891595708790156591274466654275888899268666197768095744343807221792741960603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737760171945315052583459078158020379547520187726821744294056954051064605771332525918561486915183148161470601337697555557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH1)) = N3.frac (8737760171945315052583459078158020379547520187726821744294056954051064605771332525918561486915183148161470601337697555557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737760171945315052583459078158020379547520187726821744294056954051064605771332525918561486915183148161470601337697555557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737760171945315052583459078158020379547520187726821744294056954051064605771332525918561486915183148161470601337697555557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082F01AtanDown ^ 2)) * q11EdgeS005G016082F01AtanH1)) = q11EdgeS005G016082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F01AtanDown ^ 2) 0 5 q11EdgeS005G016082F01AtanH1 q11EdgeS005G016082F01AtanH0 q11EdgeS005G016082F01AtanH1_exact hBridge33
theorem q11EdgeS005G016082F01AtanP0_exact : (q11EdgeS005G016082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G016082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4f3949f40b5f2347 : q11EdgeS005G016082F01AtanP1 = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanP1_exact : (q11EdgeS005G016082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G016082F01AtanP1 = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f3949f40b5f2347
  have hBridge2 : q11EdgeS005G016082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge10 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2980431488748820129 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F01AtanP0 * (q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2980431488748820129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2980431488748820129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F01AtanP0 * (q11EdgeS005G016082F01AtanDown ^ 2)) = q11EdgeS005G016082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F01AtanDown ^ 2) 0 q11EdgeS005G016082F01AtanP0 q11EdgeS005G016082F01AtanP1 q11EdgeS005G016082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5c01fce0bbee8f4a : q11EdgeS005G016082F01AtanP2 = N3.frac (8882971859125508327200375489595576641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanP2_exact : (q11EdgeS005G016082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G016082F01AtanP2 = N3.frac (8882971859125508327200375489595576641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5c01fce0bbee8f4a
  have hBridge2 : q11EdgeS005G016082F01AtanP1 = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f3949f40b5f2347
  have hBridge3 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge10 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2980431488748820129 : Int) * (2980431488748820129 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8882971859125508327200375489595576641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F01AtanP1 * (q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (8882971859125508327200375489595576641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8882971859125508327200375489595576641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8882971859125508327200375489595576641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F01AtanP1 * (q11EdgeS005G016082F01AtanDown ^ 2)) = q11EdgeS005G016082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F01AtanDown ^ 2) 1 q11EdgeS005G016082F01AtanP1 q11EdgeS005G016082F01AtanP2 q11EdgeS005G016082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cce1741841665fa2 : q11EdgeS005G016082F01AtanP3 = N3.frac (26475089042607313295847938967378832389321069666143006689) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanP3_exact : (q11EdgeS005G016082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G016082F01AtanP3 = N3.frac (26475089042607313295847938967378832389321069666143006689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cce1741841665fa2
  have hBridge2 : q11EdgeS005G016082F01AtanP2 = N3.frac (8882971859125508327200375489595576641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5c01fce0bbee8f4a
  have hBridge3 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge10 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8882971859125508327200375489595576641 : Int) * (2980431488748820129 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (26475089042607313295847938967378832389321069666143006689 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F01AtanP2 * (q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (26475089042607313295847938967378832389321069666143006689) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26475089042607313295847938967378832389321069666143006689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (26475089042607313295847938967378832389321069666143006689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F01AtanP2 * (q11EdgeS005G016082F01AtanDown ^ 2)) = q11EdgeS005G016082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F01AtanDown ^ 2) 2 q11EdgeS005G016082F01AtanP2 q11EdgeS005G016082F01AtanP3 q11EdgeS005G016082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_978743799b429467 : q11EdgeS005G016082F01AtanP4 = N3.frac (78907189050015689758197951796818345699743535036455046256709416433304842881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanP4_exact : (q11EdgeS005G016082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G016082F01AtanP4 = N3.frac (78907189050015689758197951796818345699743535036455046256709416433304842881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_978743799b429467
  have hBridge2 : q11EdgeS005G016082F01AtanP3 = N3.frac (26475089042607313295847938967378832389321069666143006689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cce1741841665fa2
  have hBridge3 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge10 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26475089042607313295847938967378832389321069666143006689 : Int) * (2980431488748820129 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (78907189050015689758197951796818345699743535036455046256709416433304842881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F01AtanP3 * (q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (78907189050015689758197951796818345699743535036455046256709416433304842881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78907189050015689758197951796818345699743535036455046256709416433304842881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (78907189050015689758197951796818345699743535036455046256709416433304842881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F01AtanP3 * (q11EdgeS005G016082F01AtanDown ^ 2)) = q11EdgeS005G016082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F01AtanDown ^ 2) 3 q11EdgeS005G016082F01AtanP3 q11EdgeS005G016082F01AtanP4 q11EdgeS005G016082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_534cb732660ea0f7 : q11EdgeS005G016082F01AtanP5 = N3.frac (235177470933322860132832417929101344811614320763530396932907563444576517954527089270475151649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanP5_exact : (q11EdgeS005G016082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G016082F01AtanP5 = N3.frac (235177470933322860132832417929101344811614320763530396932907563444576517954527089270475151649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_534cb732660ea0f7
  have hBridge2 : q11EdgeS005G016082F01AtanP4 = N3.frac (78907189050015689758197951796818345699743535036455046256709416433304842881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_978743799b429467
  have hBridge3 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge10 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78907189050015689758197951796818345699743535036455046256709416433304842881 : Int) * (2980431488748820129 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (235177470933322860132832417929101344811614320763530396932907563444576517954527089270475151649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F01AtanP4 * (q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (235177470933322860132832417929101344811614320763530396932907563444576517954527089270475151649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (235177470933322860132832417929101344811614320763530396932907563444576517954527089270475151649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (235177470933322860132832417929101344811614320763530396932907563444576517954527089270475151649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F01AtanP4 * (q11EdgeS005G016082F01AtanDown ^ 2)) = q11EdgeS005G016082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F01AtanDown ^ 2) 4 q11EdgeS005G016082F01AtanP4 q11EdgeS005G016082F01AtanP5 q11EdgeS005G016082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3feca9764fcc4b3c : q11EdgeS005G016082F01AtanP6 = N3.frac (700930339813985824932298175546385927948732331591264713436370535810294642940713361535790881817766442661098742721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanP6_exact : (q11EdgeS005G016082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G016082F01AtanP6 = N3.frac (700930339813985824932298175546385927948732331591264713436370535810294642940713361535790881817766442661098742721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3feca9764fcc4b3c
  have hBridge2 : q11EdgeS005G016082F01AtanP5 = N3.frac (235177470933322860132832417929101344811614320763530396932907563444576517954527089270475151649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_534cb732660ea0f7
  have hBridge3 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1726392623 : Int) * (-1726392623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2980431488748820129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F01AtanDown ^ 2) = (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanDown) := pow_two q11EdgeS005G016082F01AtanDown
  have hBridge10 : (q11EdgeS005G016082F01AtanDown ^ 2) = N3.frac (2980431488748820129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (235177470933322860132832417929101344811614320763530396932907563444576517954527089270475151649 : Int) * (2980431488748820129 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (700930339813985824932298175546385927948732331591264713436370535810294642940713361535790881817766442661098742721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F01AtanP5 * (q11EdgeS005G016082F01AtanDown ^ 2)) = N3.frac (700930339813985824932298175546385927948732331591264713436370535810294642940713361535790881817766442661098742721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (700930339813985824932298175546385927948732331591264713436370535810294642940713361535790881817766442661098742721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (700930339813985824932298175546385927948732331591264713436370535810294642940713361535790881817766442661098742721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F01AtanP5 * (q11EdgeS005G016082F01AtanDown ^ 2)) = q11EdgeS005G016082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F01AtanDown ^ 2) 5 q11EdgeS005G016082F01AtanP5 q11EdgeS005G016082F01AtanP6 q11EdgeS005G016082F01AtanP5_exact hBridge19
def q11EdgeS005G016082F01AtanSeries : QI := ⟨((-59268332137829631999921982167502903811344531702205559619024377171113615696747720191581385059509928151116134299544246728000695114515008876470819170500566887 : Rat) / (45045 * 2 ^ 507)), ((-59268332120664206774215943341495488749061117052062348510426099697265300512012340844874683377347599918363218435204235993694298517749462378741677697868406937 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G016082F01AtanShifted : QI := ⟨((828878789470422653642955624043364143908371821407460485011828408156778938258996530238986002735202616242761957481228647298807434726416570583174783961681973071130252919350089 : Rat) / (4295825958251953125 * 2 ^ 507)), ((165775757894411935232310065990950330345904914347038588800699477245927198334960975996093187982955908391724020052151434261081385417204107025355950710979090310367315680367243 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G016082F01AtanPositive : QI := ⟨((399687449587533790597108113400294749168973816461846336928982708463853493905876466694546605662060872650431175895061776051668351288355758585169043722092563599385734117780853 : Rat) / (859165191650390625 * 2 ^ 507)), ((1998437247939305975513134899373596221350027211658790266916099039005650514976579529629977757168290014878946450313237083998758490664574038194463017263802603089578793893977271 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G016082F01AtanValue : QI := ⟨((1220775662787 : Rat) / 1099511627776), ((1220775662789 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a6e1f308fc3f2567 : q11EdgeS005G016082F01AtanSeries.lo = N3.frac (-59268332137829631999921982167502903811344531702205559619024377171113615696747720191581385059509928151116134299544246728000695114515008876470819170500566887) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_040b4198657762f7 : q11EdgeS005G016082F01AtanSeries.hi = N3.frac (-59268332120664206774215943341495488749061117052062348510426099697265300512012340844874683377347599918363218435204235993694298517749462378741677697868406937) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanSeries_exact : atser q11EdgeS005G016082F01AtanRatio = q11EdgeS005G016082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082F01AtanRatio q11EdgeS005G016082F01AtanDown q11EdgeS005G016082F01AtanUp q11EdgeS005G016082F01AtanH0 q11EdgeS005G016082F01AtanP6 q11EdgeS005G016082F01AtanSeries
    q11EdgeS005G016082F01AtanDown_exact q11EdgeS005G016082F01AtanUp_exact q11EdgeS005G016082F01AtanH0_exact q11EdgeS005G016082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F01AtanDown = N3.frac (-1726392623) (549755813888) := by simp only [q11EdgeS005G016082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082F01AtanUp = N3.frac (-3452785245) (1099511627776) := by simp only [q11EdgeS005G016082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082F01AtanH0 = N3.frac (8737760171945315052583459078158020379547520187726821744294056954051064605771332525918561486915183148161470601337697555557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e085ab7514c14324
  have hBridge7 : q11EdgeS005G016082F01AtanP6 = N3.frac (700930339813985824932298175546385927948732331591264713436370535810294642940713361535790881817766442661098742721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3feca9764fcc4b3c
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-1726392623 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-1726392623 : Int) * (8737760171945315052583459078158020379547520187726821744294056954051064605771332525918561486915183148161470601337697555557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-15084804702389603466190940844354386811534498930035160198585252268215607900700031697625760849782283213679878858980774991718737456011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanH0) = N3.frac (-15084804702389603466190940844354386811534498930035160198585252268215607900700031697625760849782283213679878858980774991718737456011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G016082F01AtanDown) = N3.frac (1726392623) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1726392623) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1726392623 : Int) * (700930339813985824932298175546385927948732331591264713436370535810294642940713361535790881817766442661098742721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1210080967891748320389689044699639660321701019460749252516759072917449999029266573712921328840856816947073358508109347183 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G016082F01AtanDown) * q11EdgeS005G016082F01AtanP6) = N3.frac (1210080967891748320389689044699639660321701019460749252516759072917449999029266573712921328840856816947073358508109347183) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1210080967891748320389689044699639660321701019460749252516759072917449999029266573712921328840856816947073358508109347183 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1210080967891748320389689044699639660321701019460749252516759072917449999029266573712921328840856816947073358508109347183 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G016082F01AtanDown) * q11EdgeS005G016082F01AtanP6) / (13 : Rat)) = N3.frac (1210080967891748320389689044699639660321701019460749252516759072917449999029266573712921328840856816947073358508109347183) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-15084804702389603466190940844354386811534498930035160198585252268215607900700031697625760849782283213679878858980774991718737456011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1210080967891748320389689044699639660321701019460749252516759072917449999029266573712921328840856816947073358508109347183 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-59268332137829631999921982167502903811344531702205559619024377171113615696747720191581385059509928151116134299544246728000695114515008876470819170500566887 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanH0) - (((-q11EdgeS005G016082F01AtanDown) * q11EdgeS005G016082F01AtanP6) / (13 : Rat))) = N3.frac (-59268332137829631999921982167502903811344531702205559619024377171113615696747720191581385059509928151116134299544246728000695114515008876470819170500566887) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-15084804702389603466190940844354386811534498930035160198585252268215607900700031697625760849782283213679878858980774991718737456011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1210080967891748320389689044699639660321701019460749252516759072917449999029266573712921328840856816947073358508109347183 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-59268332137829631999921982167494517950237041886345259073944608668267586308682857199261443919134610222622861482188416183191827976773565658096357972724588697 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanH0) + (((-q11EdgeS005G016082F01AtanDown) * q11EdgeS005G016082F01AtanP6) / (13 : Rat))) = N3.frac (-59268332137829631999921982167494517950237041886345259073944608668267586308682857199261443919134610222622861482188416183191827976773565658096357972724588697) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-3452785245 : Int) * 549755813888 - (-1726392623 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G016082F01AtanUp - q11EdgeS005G016082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-59268332137829631999921982167494517950237041886345259073944608668267586308682857199261443919134610222622861482188416183191827976773565658096357972724588697 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-59268332120664206774215943341495488749061117052062348510426099697265300512012340844874683377347599918363218435204235993694298517749462378741677697868406937 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanH0) + (((-q11EdgeS005G016082F01AtanDown) * q11EdgeS005G016082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G016082F01AtanUp - q11EdgeS005G016082F01AtanDown)) = N3.frac (-59268332120664206774215943341495488749061117052062348510426099697265300512012340844874683377347599918363218435204235993694298517749462378741677697868406937) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G016082F01AtanSeries.lo = N3.frac (-59268332137829631999921982167502903811344531702205559619024377171113615696747720191581385059509928151116134299544246728000695114515008876470819170500566887) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6e1f308fc3f2567
  have hBridge53 : q11EdgeS005G016082F01AtanSeries.hi = N3.frac (-59268332120664206774215943341495488749061117052062348510426099697265300512012340844874683377347599918363218435204235993694298517749462378741677697868406937) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_040b4198657762f7
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-59268332137829631999921982167502903811344531702205559619024377171113615696747720191581385059509928151116134299544246728000695114515008876470819170500566887 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-59268332137829631999921982167502903811344531702205559619024377171113615696747720191581385059509928151116134299544246728000695114515008876470819170500566887 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanH0) - (((-q11EdgeS005G016082F01AtanDown) * q11EdgeS005G016082F01AtanP6) / (13 : Rat))) = q11EdgeS005G016082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-59268332120664206774215943341495488749061117052062348510426099697265300512012340844874683377347599918363218435204235993694298517749462378741677697868406937 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-59268332120664206774215943341495488749061117052062348510426099697265300512012340844874683377347599918363218435204235993694298517749462378741677697868406937 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G016082F01AtanDown * q11EdgeS005G016082F01AtanH0) + (((-q11EdgeS005G016082F01AtanDown) * q11EdgeS005G016082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G016082F01AtanUp - q11EdgeS005G016082F01AtanDown)) = q11EdgeS005G016082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_11302a59566ca343 : q11EdgeS005G016082F01AtanShifted.lo = N3.frac (828878789470422653642955624043364143908371821407460485011828408156778938258996530238986002735202616242761957481228647298807434726416570583174783961681973071130252919350089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_412952492561f3a5 : q11EdgeS005G016082F01AtanShifted.hi = N3.frac (165775757894411935232310065990950330345904914347038588800699477245927198334960975996093187982955908391724020052151434261081385417204107025355950710979090310367315680367243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanShifted_exact : atanS q11EdgeS005G016082F01AtanReduced = q11EdgeS005G016082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082F01AtanReduced q11EdgeS005G016082F01AtanRatio q11EdgeS005G016082F01AtanIndex q11EdgeS005G016082F01AtanSeries q11EdgeS005G016082F01AtanShifted
    q11EdgeS005G016082F01AtanIndex_exact q11EdgeS005G016082F01AtanRatio_exact q11EdgeS005G016082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082F01AtanSeries.lo = N3.frac (-59268332137829631999921982167502903811344531702205559619024377171113615696747720191581385059509928151116134299544246728000695114515008876470819170500566887) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6e1f308fc3f2567
  have hBridge9 : q11EdgeS005G016082F01AtanSeries.hi = N3.frac (-59268332120664206774215943341495488749061117052062348510426099697265300512012340844874683377347599918363218435204235993694298517749462378741677697868406937) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_040b4198657762f7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-59268332137829631999921982167502903811344531702205559619024377171113615696747720191581385059509928151116134299544246728000695114515008876470819170500566887 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (828878789470422653642955624043364143908371821407460485011828408156778938258996530238986002735202616242761957481228647298807434726416570583174783961681973071130252919350089 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G016082F01AtanSeries.lo) = N3.frac (828878789470422653642955624043364143908371821407460485011828408156778938258996530238986002735202616242761957481228647298807434726416570583174783961681973071130252919350089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-59268332120664206774215943341495488749061117052062348510426099697265300512012340844874683377347599918363218435204235993694298517749462378741677697868406937 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (165775757894411935232310065990950330345904914347038588800699477245927198334960975996093187982955908391724020052151434261081385417204107025355950710979090310367315680367243 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G016082F01AtanSeries.hi) = N3.frac (165775757894411935232310065990950330345904914347038588800699477245927198334960975996093187982955908391724020052151434261081385417204107025355950710979090310367315680367243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082F01AtanShifted.lo = N3.frac (828878789470422653642955624043364143908371821407460485011828408156778938258996530238986002735202616242761957481228647298807434726416570583174783961681973071130252919350089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11302a59566ca343
  have hBridge21 : q11EdgeS005G016082F01AtanShifted.hi = N3.frac (165775757894411935232310065990950330345904914347038588800699477245927198334960975996093187982955908391724020052151434261081385417204107025355950710979090310367315680367243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_412952492561f3a5
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (828878789470422653642955624043364143908371821407460485011828408156778938258996530238986002735202616242761957481228647298807434726416570583174783961681973071130252919350089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (828878789470422653642955624043364143908371821407460485011828408156778938258996530238986002735202616242761957481228647298807434726416570583174783961681973071130252919350089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G016082F01AtanSeries.lo) = q11EdgeS005G016082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (165775757894411935232310065990950330345904914347038588800699477245927198334960975996093187982955908391724020052151434261081385417204107025355950710979090310367315680367243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (165775757894411935232310065990950330345904914347038588800699477245927198334960975996093187982955908391724020052151434261081385417204107025355950710979090310367315680367243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G016082F01AtanSeries.hi) = q11EdgeS005G016082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8eb132519a8be5de : q11EdgeS005G016082F01AtanPositive.lo = N3.frac (399687449587533790597108113400294749168973816461846336928982708463853493905876466694546605662060872650431175895061776051668351288355758585169043722092563599385734117780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48f2eca764ff6c07 : q11EdgeS005G016082F01AtanPositive.hi = N3.frac (1998437247939305975513134899373596221350027211658790266916099039005650514976579529629977757168290014878946450313237083998758490664574038194463017263802603089578793893977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F01AtanPositive_exact : atanP q11EdgeS005G016082F01AtanMagnitude = q11EdgeS005G016082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082F01AtanMagnitude q11EdgeS005G016082F01AtanReduced q11EdgeS005G016082F01AtanShifted q11EdgeS005G016082F01AtanPositive
    q11EdgeS005G016082F01AtanReduced_exact q11EdgeS005G016082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F01AtanMagnitude = N3.frac (354779186612091307229) (175999139655000000000) := by simp only [q11EdgeS005G016082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 175999139655000000000 < (354779186612091307229 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G016082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G016082F01AtanShifted.lo = N3.frac (828878789470422653642955624043364143908371821407460485011828408156778938258996530238986002735202616242761957481228647298807434726416570583174783961681973071130252919350089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11302a59566ca343
  have hBridge24 : q11EdgeS005G016082F01AtanShifted.hi = N3.frac (165775757894411935232310065990950330345904914347038588800699477245927198334960975996093187982955908391724020052151434261081385417204107025355950710979090310367315680367243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_412952492561f3a5
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (165775757894411935232310065990950330345904914347038588800699477245927198334960975996093187982955908391724020052151434261081385417204107025355950710979090310367315680367243 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (399687449587533790597108113400294749168973816461846336928982708463853493905876466694546605662060872650431175895061776051668351288355758585169043722092563599385734117780853 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082F01AtanShifted.hi) = N3.frac (399687449587533790597108113400294749168973816461846336928982708463853493905876466694546605662060872650431175895061776051668351288355758585169043722092563599385734117780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (828878789470422653642955624043364143908371821407460485011828408156778938258996530238986002735202616242761957481228647298807434726416570583174783961681973071130252919350089 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1998437247939305975513134899373596221350027211658790266916099039005650514976579529629977757168290014878946450313237083998758490664574038194463017263802603089578793893977271 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082F01AtanShifted.lo) = N3.frac (1998437247939305975513134899373596221350027211658790266916099039005650514976579529629977757168290014878946450313237083998758490664574038194463017263802603089578793893977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G016082F01AtanPositive.lo = N3.frac (399687449587533790597108113400294749168973816461846336928982708463853493905876466694546605662060872650431175895061776051668351288355758585169043722092563599385734117780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8eb132519a8be5de
  have hBridge46 : q11EdgeS005G016082F01AtanPositive.hi = N3.frac (1998437247939305975513134899373596221350027211658790266916099039005650514976579529629977757168290014878946450313237083998758490664574038194463017263802603089578793893977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48f2eca764ff6c07
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (399687449587533790597108113400294749168973816461846336928982708463853493905876466694546605662060872650431175895061776051668351288355758585169043722092563599385734117780853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (399687449587533790597108113400294749168973816461846336928982708463853493905876466694546605662060872650431175895061776051668351288355758585169043722092563599385734117780853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082F01AtanShifted.hi) = q11EdgeS005G016082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1998437247939305975513134899373596221350027211658790266916099039005650514976579529629977757168290014878946450313237083998758490664574038194463017263802603089578793893977271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1998437247939305975513134899373596221350027211658790266916099039005650514976579529629977757168290014878946450313237083998758490664574038194463017263802603089578793893977271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082F01AtanShifted.lo) = q11EdgeS005G016082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G016082F01AtanValue_exact : atanI q11EdgeS005G016082F01AtanArgument = q11EdgeS005G016082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082F01AtanArgument q11EdgeS005G016082F01AtanMagnitude q11EdgeS005G016082F01AtanPositive q11EdgeS005G016082F01AtanValue
    q11EdgeS005G016082F01AtanMagnitude_exact q11EdgeS005G016082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F01AtanArgument = N3.frac (354779186612091307229) (175999139655000000000) := by simp only [q11EdgeS005G016082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 175999139655000000000 ≤ (354779186612091307229 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G016082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082F01AtanPositive.lo = N3.frac (399687449587533790597108113400294749168973816461846336928982708463853493905876466694546605662060872650431175895061776051668351288355758585169043722092563599385734117780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8eb132519a8be5de
  have hBridge10 : q11EdgeS005G016082F01AtanPositive.hi = N3.frac (1998437247939305975513134899373596221350027211658790266916099039005650514976579529629977757168290014878946450313237083998758490664574038194463017263802603089578793893977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48f2eca764ff6c07
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1220775662787 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (399687449587533790597108113400294749168973816461846336928982708463853493905876466694546605662060872650431175895061776051668351288355758585169043722092563599385734117780853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61089673282146593297222512062101359807121908352739041864290473699348771182180887225545470703614714012406905170871807417177751359694104506273540488031673553964986875772928 rfl
  have hInt13 : (399687449587533790597108113400294749168973816461846336928982708463853493905876466694546605662060872650431175895061776051668351288355758585169043722092563599385734117780853 : Int) * 1099511627776 < ((1220775662787 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 298895385147252114062992648810943571373538836188300639391263382931242895954168149211751651632372475340282769356779421583335411045358159971478372415443526446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS005G016082F01AtanPositive.lo) = N3.frac (1220775662787) 1099511627776 := root129_rdn_cert (1220775662787 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1220775662789 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1998437247939305975513134899373596221350027211658790266916099039005650514976579529629977757168290014878946450313237083998758490664574038194463017263802603089578793893977271 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 305448378284965693549391162656384828544622719120477325931759558839760523944483135780807098462700615957261727261478097978889314824327367082055983964538416577758799956279295 rfl
  have hInt17 : (1998437247939305975513134899373596221350027211658790266916099039005650514976579529629977757168290014878946450313237083998758490664574038194463017263802603089578793893977271 : Int) * 1099511627776 ≤ (1220775662789 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1494476913862027843251684641708839827358681003584721080346009724313197811737262046405678513217235330806186645376778047023676497200933955306703580552837583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS005G016082F01AtanPositive.hi) = N3.frac (1220775662789) 1099511627776 := root129_rup_cert (1220775662789 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G016082F01AtanValue.lo = N3.frac (1220775662787) (1099511627776) := by simp only [q11EdgeS005G016082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G016082F01AtanValue.hi = N3.frac (1220775662789) (1099511627776) := by simp only [q11EdgeS005G016082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1220775662787 : Int) * 1099511627776 = (1220775662787 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G016082F01AtanPositive.lo) = q11EdgeS005G016082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1220775662789 : Int) * 1099511627776 = (1220775662789 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G016082F01AtanPositive.hi) = q11EdgeS005G016082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G016082F01 : EV := ⟨⟨((945485415125 : Rat) / 1099511627776), ((472742708101 : Rat) / 549755813888)⟩, ⟨((1883977258439 : Rat) / 2199023255552), ((1883977259457 : Rat) / 2199023255552)⟩, ⟨((1220775662787 : Rat) / 1099511627776), ((1220775662789 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G016082F01AtU_exact : edge q11EdgeS005G016082F01U q11EdgeS005G016082Y = q11EdgeS005G016082F01 := by
  refine q11Edge082_exact q11EdgeS005G016082F01U q11EdgeS005G016082Y q11EdgeS005G016082F01LogArgument q11EdgeS005G016082F01AtanArgument q11EdgeS005G016082F01LogValue q11EdgeS005G016082F01AtanValue q11EdgeS005G016082F01
    q11EdgeS005G016082F01LogArgument_exact q11EdgeS005G016082F01AtanArgument_exact q11EdgeS005G016082F01LogValue_exact q11EdgeS005G016082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F01U = N3.frac (354779186612091307229) (168135417552297605000) := by simp only [q11EdgeS005G016082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 168135417552297605000 ≤ (354779186612091307229 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G016082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082F01LogValue.lo = N3.frac (1883977258439) (1099511627776) := by simp only [q11EdgeS005G016082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082F01LogValue.hi = N3.frac (1883977259457) (1099511627776) := by simp only [q11EdgeS005G016082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1883977258439 : Int) * (2199023255552 : Int) = (1883977258439 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.lo) = N3.frac (1883977258439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1883977259457 : Int) * (2199023255552 : Int) = (1883977259457 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.hi) = N3.frac (1883977259457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082F01AtanValue.lo = N3.frac (1220775662787) (1099511627776) := by simp only [q11EdgeS005G016082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082F01AtanValue.hi = N3.frac (1220775662789) (1099511627776) := by simp only [q11EdgeS005G016082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1883977258439 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-315045997113 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.lo) - (1 : Rat)) = N3.frac (-315045997113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (354779186612091307229 : Int) * (-315045997113 : Int) * (369733693279448362564672552960000 : Int) = (-111771762601145406228159930029877 : Int) * 168135417552297605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.lo) - (1 : Rat))) = N3.frac (-111771762601145406228159930029877) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (1220775662787 : Int) * (577708895749138066507300864 : Int) = (671423332382107498495265625 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082F01AtanValue.lo) = N3.frac (671423332382107498495265625) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-111771762601145406228159930029877 : Int) * 577708895749138066507300864 + (671423332382107498495265625 : Int) * 369733693279448362564672552960000) * (369733693279448362564672552960000 : Int) = (317939170123403392808810069970123 : Int) * 369733693279448362564672552960000 * 577708895749138066507300864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F01AtanValue.lo)) = N3.frac (317939170123403392808810069970123) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1883977259457 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-315045996095 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.hi) - (1 : Rat)) = N3.frac (-315045996095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (73946738655889672512934510592000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (354779186612091307229 : Int) * (-315045996095 : Int) * (73946738655889672512934510592000 : Int) = (-22354352447996038851410195854151 : Int) * 168135417552297605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.hi) - (1 : Rat))) = N3.frac (-22354352447996038851410195854151) (73946738655889672512934510592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (1220775662789 : Int) * (577708895749138066507300864 : Int) = (671423332383207493118109375 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082F01AtanValue.hi) = N3.frac (671423332383207493118109375) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (73946738655889672512934510592000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (73946738655889672512934510592000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-22354352447996038851410195854151 : Int) * 577708895749138066507300864 + (671423332383207493118109375 : Int) * 73946738655889672512934510592000) * (73946738655889672512934510592000 : Int) = (63587834097054520267707804145849 : Int) * 73946738655889672512934510592000 * 577708895749138066507300864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F01AtanValue.hi)) = N3.frac (63587834097054520267707804145849) (73946738655889672512934510592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (369733693279448362564672552960000 : Nat) := by decide +kernel
  have hInt79 : (945485415125 : Int) * 369733693279448362564672552960000 ≤ (317939170123403392808810069970123 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (317939170123403392808810069970123 : Int) * 1099511627776 < ((945485415125 : Int)+1) * 369733693279448362564672552960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F01AtanValue.lo))) = N3.frac (945485415125) 1099511627776 := root129_rdn_cert (945485415125 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (73946738655889672512934510592000 : Nat) := by decide +kernel
  have hInt83 : ((945485416202 : Int)-1) * 73946738655889672512934510592000 < (63587834097054520267707804145849 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (63587834097054520267707804145849 : Int) * 1099511627776 ≤ (945485416202 : Int) * 73946738655889672512934510592000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F01AtanValue.hi))) = N3.frac (945485416202) 1099511627776 := root129_rup_cert (945485416202 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082F01.g.lo = N3.frac (945485415125) (1099511627776) := by simp only [q11EdgeS005G016082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (945485415125 : Int) * 1099511627776 = (945485415125 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F01AtanValue.lo))) = q11EdgeS005G016082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082F01.g.hi = N3.frac (472742708101) (549755813888) := by simp only [q11EdgeS005G016082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (945485416202 : Int) * 549755813888 = (472742708101 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F01AtanValue.hi))) = q11EdgeS005G016082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082F01.l.lo = N3.frac (1883977258439) (2199023255552) := by simp only [q11EdgeS005G016082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1883977258439 : Int) * 2199023255552 = (1883977258439 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.lo) = q11EdgeS005G016082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082F01.l.hi = N3.frac (1883977259457) (2199023255552) := by simp only [q11EdgeS005G016082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1883977259457 : Int) * 2199023255552 = (1883977259457 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F01LogValue.hi) = q11EdgeS005G016082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082F01.a.lo = N3.frac (1220775662787) (1099511627776) := by simp only [q11EdgeS005G016082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1220775662787 : Int) * 1099511627776 = (1220775662787 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082F01AtanValue.lo = q11EdgeS005G016082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082F01.a.hi = N3.frac (1220775662789) (1099511627776) := by simp only [q11EdgeS005G016082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1220775662789 : Int) * 1099511627776 = (1220775662789 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082F01AtanValue.hi = q11EdgeS005G016082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082F01_exact : edge (q11EdgeS005G016082X + frequencyEdge 1) q11EdgeS005G016082Y = q11EdgeS005G016082F01 := by
  rw [q11EdgeS005G016082F01U_exact]
  exact q11EdgeS005G016082F01AtU_exact

end Li2Lean.P0.Q11Data
end
