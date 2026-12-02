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

def q11EdgeS005G016082E0U : Rat := ((102576060283644899729 : Rat) / 168135417552297605000)
def q11EdgeS005G016082E0LogArgument : Rat := ((41497545302614146106071204622274464273441 : Rat) / 28269518635485465554585214488736025000000)
def q11EdgeS005G016082E0AtanArgument : Rat := ((102576060283644899729 : Rat) / 175999139655000000000)
theorem q11EdgeS005G016082E0U_exact : q11EdgeS005G016082X = q11EdgeS005G016082E0U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E0U = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (102576060283644899729 : Int) * 168135417552297605000 = (102576060283644899729 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082X = q11EdgeS005G016082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G016082E0LogArgument_exact : q11EdgeS005G016082E0U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082E0LogArgument := by
  have hBridge1 : q11EdgeS005G016082E0U = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (102576060283644899729 : Int) * (102576060283644899729 : Int) * (28269518635485465554585214488736025000000 : Int) = (10521848143313952587046204622274464273441 : Int) * 168135417552297605000 * 168135417552297605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E0U * q11EdgeS005G016082E0U) = N3.frac (10521848143313952587046204622274464273441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0U ^ 2) = (q11EdgeS005G016082E0U * q11EdgeS005G016082E0U) := pow_two q11EdgeS005G016082E0U
  have hBridge8 : (q11EdgeS005G016082E0U ^ 2) = N3.frac (10521848143313952587046204622274464273441) (28269518635485465554585214488736025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10521848143313952587046204622274464273441 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 28269518635485465554585214488736025000000) * (28269518635485465554585214488736025000000 : Int) = (41497545302614146106071204622274464273441 : Int) * 28269518635485465554585214488736025000000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082E0U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (41497545302614146106071204622274464273441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082E0LogArgument = N3.frac (41497545302614146106071204622274464273441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41497545302614146106071204622274464273441 : Int) * 28269518635485465554585214488736025000000 = (41497545302614146106071204622274464273441 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082E0U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082E0AtanArgument_exact : q11EdgeS005G016082E0U / q11EdgeS005G016082Y = q11EdgeS005G016082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G016082E0U = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (102576060283644899729 : Int) * 33627083510459521 * (175999139655000000000 : Int) = (102576060283644899729 : Int) * 168135417552297605000 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E0U / q11EdgeS005G016082Y) = N3.frac (102576060283644899729) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082E0AtanArgument = N3.frac (102576060283644899729) (175999139655000000000) := by simp only [q11EdgeS005G016082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (102576060283644899729 : Int) * 175999139655000000000 = (102576060283644899729 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082E0U / q11EdgeS005G016082Y) = q11EdgeS005G016082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082E0LogK : Int := 1
def q11EdgeS005G016082E0LogDown : Rat := ((807000539569 : Rat) / 1099511627776)
def q11EdgeS005G016082E0LogUp : Rat := ((403500269785 : Rat) / 549755813888)
def q11EdgeS005G016082E0LogY : Rat := ((-292511088207 : Rat) / 1906512167345)
theorem q11EdgeS005G016082E0LogK_exact : logRed q11EdgeS005G016082E0LogArgument = q11EdgeS005G016082E0LogK := by
  have hBridge1 : q11EdgeS005G016082E0LogArgument = N3.frac (41497545302614146106071204622274464273441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28269518635485465554585214488736025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-10804256811316685378494799623462370863839 : Int) * 41497545302614146106071204622274464273441 + (15859843327006554895159167098828835469867 : Int) * 28269518635485465554585214488736025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082E0LogArgument.num = (41497545302614146106071204622274464273441 : Int) ∧ q11EdgeS005G016082E0LogArgument.den = (28269518635485465554585214488736025000000 : Nat) := N3.canonical hInt2 (-10804256811316685378494799623462370863839) (15859843327006554895159167098828835469867) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41497545302614146106071204622274464273441 := by decide +kernel
  have hInt6 : (41497545302614146106071204622274464273441 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 41497545302614146106071204622274464273441 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28269518635485465554585214488736025000000 := by decide +kernel
  have hInt9 : (28269518635485465554585214488736025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28269518635485465554585214488736025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41497545302614146106071204622274464273441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (41497545302614146106071204622274464273441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082E0LogArgument / pow2z (0 : Int)) = N3.frac (41497545302614146106071204622274464273441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 28269518635485465554585214488736025000000 < (41497545302614146106071204622274464273441 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G016082E0LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082E0LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41497545302614146106071204622274464273441 : Int) - (Nat.log2 28269518635485465554585214488736025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G016082E0LogArgument (0) he hBridge42
theorem q11EdgeS005G016082E0LogDown_exact : rdn (q11EdgeS005G016082E0LogArgument / pow2z q11EdgeS005G016082E0LogK) = q11EdgeS005G016082E0LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G016082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G016082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E0LogArgument = N3.frac (41497545302614146106071204622274464273441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56539037270970931109170428977472050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41497545302614146106071204622274464273441 : Int) * 1 * (56539037270970931109170428977472050000000 : Int) = (41497545302614146106071204622274464273441 : Int) * 28269518635485465554585214488736025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E0LogArgument / pow2z q11EdgeS005G016082E0LogK) = N3.frac (41497545302614146106071204622274464273441) (56539037270970931109170428977472050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56539037270970931109170428977472050000000 : Nat) := by decide +kernel
  have hInt17 : (807000539569 : Int) * 56539037270970931109170428977472050000000 ≤ (41497545302614146106071204622274464273441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (41497545302614146106071204622274464273441 : Int) * 1099511627776 < ((807000539569 : Int)+1) * 56539037270970931109170428977472050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082E0LogArgument / pow2z q11EdgeS005G016082E0LogK)) = N3.frac (807000539569) 1099511627776 := root129_rdn_cert (807000539569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082E0LogDown = N3.frac (807000539569) (1099511627776) := by simp only [q11EdgeS005G016082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (807000539569 : Int) * 1099511627776 = (807000539569 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082E0LogArgument / pow2z q11EdgeS005G016082E0LogK)) = q11EdgeS005G016082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082E0LogUp_exact : rup (q11EdgeS005G016082E0LogArgument / pow2z q11EdgeS005G016082E0LogK) = q11EdgeS005G016082E0LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G016082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G016082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E0LogArgument = N3.frac (41497545302614146106071204622274464273441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56539037270970931109170428977472050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41497545302614146106071204622274464273441 : Int) * 1 * (56539037270970931109170428977472050000000 : Int) = (41497545302614146106071204622274464273441 : Int) * 28269518635485465554585214488736025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E0LogArgument / pow2z q11EdgeS005G016082E0LogK) = N3.frac (41497545302614146106071204622274464273441) (56539037270970931109170428977472050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56539037270970931109170428977472050000000 : Nat) := by decide +kernel
  have hInt17 : ((807000539570 : Int)-1) * 56539037270970931109170428977472050000000 < (41497545302614146106071204622274464273441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (41497545302614146106071204622274464273441 : Int) * 1099511627776 ≤ (807000539570 : Int) * 56539037270970931109170428977472050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082E0LogArgument / pow2z q11EdgeS005G016082E0LogK)) = N3.frac (807000539570) 1099511627776 := root129_rup_cert (807000539570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082E0LogUp = N3.frac (403500269785) (549755813888) := by simp only [q11EdgeS005G016082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (807000539570 : Int) * 549755813888 = (403500269785 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082E0LogArgument / pow2z q11EdgeS005G016082E0LogK)) = q11EdgeS005G016082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082E0LogY_exact : logCoordinate q11EdgeS005G016082E0LogDown = q11EdgeS005G016082E0LogY := by
  have hBridge1 : q11EdgeS005G016082E0LogDown = N3.frac (807000539569) (1099511627776) := by simp only [q11EdgeS005G016082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((807000539569 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-292511088207 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082E0LogDown - (1 : Rat)) = N3.frac (-292511088207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((807000539569 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1906512167345 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082E0LogDown + (1 : Rat)) = N3.frac (1906512167345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-292511088207 : Int) * 1099511627776 * (1906512167345 : Int) = (-292511088207 : Int) * 1099511627776 * (1906512167345 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082E0LogDown - (1 : Rat)) / (q11EdgeS005G016082E0LogDown + (1 : Rat))) = N3.frac (-292511088207) (1906512167345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082E0LogDown = ((q11EdgeS005G016082E0LogDown - (1 : Rat)) / (q11EdgeS005G016082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082E0LogDown = N3.frac (-292511088207) (1906512167345) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-292511088207 : Int) * 1906512167345 = (-292511088207 : Int) * 1906512167345 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082E0LogDown = q11EdgeS005G016082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082E0LogH0 : Rat := ((49241306334420540791502299961244496062003233167446622367211944562091988097717368103642825258359891188031730205924711547063068 : Rat) / 48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125)
def q11EdgeS005G016082E0LogH1 : Rat := ((13633331973211302226006913134312142156872672175862406605527037974217853272322265827467373567252967021 : Rat) / 40320752636177176371706436330623838585858140336842681085743156248981138332723170018767535805027734375)
def q11EdgeS005G016082E0LogH2 : Rat := ((752200867956110764862171837675397732620584865726509312429487131904237395168 : Rat) / 3697670537197406692565889990539158757417969971606065950144135570901663078125)
def q11EdgeS005G016082E0LogH3 : Rat := ((148040619101306003786078286375054454700632543884407 : Rat) / 1017300013595734137109576889242432868356987420698125)
def q11EdgeS005G016082E0LogH4 : Rat := ((40752739717096212138112916 : Rat) / 359844075779218399150553475)
def q11EdgeS005G016082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082E0LogP1 : Rat := ((85562736724043334474849 : Rat) / 3634788644234529284349025)
def q11EdgeS005G016082E0LogP2 : Rat := ((7320981915707953884701157451186062438613572801 : Rat) / 13211688488256287494929569990161465822818018450625)
def q11EdgeS005G016082E0LogP3 : Rat := ((626403248215202069216114416579549776126768152512935687400974964982049 : Rat) / 48021695288278008994362207669339724122311298332546311040832929492229390625)
def q11EdgeS005G016082E0LogP4 : Rat := ((53596776210122902398603536462264776564518576690833504240574310757367010048865569258126985601 : Rat) / 174548712710723707236824399699670296908476797994989961410143533545372893215251818263062925562890625)
def q11EdgeS005G016082E0LogP5 : Rat := ((4585886852124214989765127548029286604692134644602604002341999512028714226568977708139932161610100282570374719649249 : Rat) / 634447678826693772762079541284416992560665898564861382970446687797664415545023589577388167364799689012538072846150400390625)
def q11EdgeS005G016082E0LogP6 : Rat := ((392381029374556054312901699565007360510960331829578357771361836752188742611105104057018989147122261969636837233413415507681421806892238401 : Rat) / 2306083218360222329373247782200964069926908458701093992837234591368273386386566741566639944779841882791891503780864667160845510497554245058837890625)
theorem q11EdgeS005G016082E0LogH6_exact : hsum (q11EdgeS005G016082E0LogY ^ 2) 6 0 = q11EdgeS005G016082E0LogH6 := by
  have hBridge1 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge8 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082E0LogH5_exact : hsum (q11EdgeS005G016082E0LogY ^ 2) 5 1 = q11EdgeS005G016082E0LogH5 := by
  have hBridge1 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge8 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (85562736724043334474849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3634788644234529284349025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH6)) = q11EdgeS005G016082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082E0LogY ^ 2) 5 0 q11EdgeS005G016082E0LogH6 q11EdgeS005G016082E0LogH5 q11EdgeS005G016082E0LogH6_exact hBridge32
theorem q11EdgeS005G016082E0LogH4_exact : hsum (q11EdgeS005G016082E0LogY ^ 2) 4 2 = q11EdgeS005G016082E0LogH4 := by
  have hBridge1 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge8 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E0LogH4 = N3.frac (40752739717096212138112916) (359844075779218399150553475) := by simp only [q11EdgeS005G016082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39982675086579822127839275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (85562736724043334474849 : Int) * (1 : Int) * (39982675086579822127839275 : Int) = (85562736724043334474849 : Int) * 3634788644234529284349025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH5) = N3.frac (85562736724043334474849) (39982675086579822127839275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39982675086579822127839275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (359844075779218399150553475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39982675086579822127839275 + (85562736724043334474849 : Int) * 9) * (359844075779218399150553475 : Int) = (40752739717096212138112916 : Int) * 9 * 39982675086579822127839275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH5)) = N3.frac (40752739717096212138112916) (359844075779218399150553475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359844075779218399150553475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (359844075779218399150553475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40752739717096212138112916 : Int) * 359844075779218399150553475 = (40752739717096212138112916 : Int) * 359844075779218399150553475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH5)) = q11EdgeS005G016082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082E0LogY ^ 2) 4 1 q11EdgeS005G016082E0LogH5 q11EdgeS005G016082E0LogH4 q11EdgeS005G016082E0LogH5_exact hBridge32
theorem q11EdgeS005G016082E0LogH3_exact : hsum (q11EdgeS005G016082E0LogY ^ 2) 3 3 = q11EdgeS005G016082E0LogH3 := by
  have hBridge1 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge8 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E0LogH3 = N3.frac (148040619101306003786078286375054454700632543884407) (1017300013595734137109576889242432868356987420698125) := by simp only [q11EdgeS005G016082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082E0LogH4 = N3.frac (40752739717096212138112916) (359844075779218399150553475) := by simp only [q11EdgeS005G016082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (359844075779218399150553475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (145328573370819162444225269891776124050998202956875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (85562736724043334474849 : Int) * (40752739717096212138112916 : Int) * (145328573370819162444225269891776124050998202956875 : Int) = (387435104355263048836145211896904378519191561076 : Int) * 3634788644234529284349025 * 359844075779218399150553475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH4) = N3.frac (387435104355263048836145211896904378519191561076) (145328573370819162444225269891776124050998202956875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (145328573370819162444225269891776124050998202956875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1017300013595734137109576889242432868356987420698125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 145328573370819162444225269891776124050998202956875 + (387435104355263048836145211896904378519191561076 : Int) * 7) * (1017300013595734137109576889242432868356987420698125 : Int) = (148040619101306003786078286375054454700632543884407 : Int) * 7 * 145328573370819162444225269891776124050998202956875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH4)) = N3.frac (148040619101306003786078286375054454700632543884407) (1017300013595734137109576889242432868356987420698125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1017300013595734137109576889242432868356987420698125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1017300013595734137109576889242432868356987420698125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (148040619101306003786078286375054454700632543884407 : Int) * 1017300013595734137109576889242432868356987420698125 = (148040619101306003786078286375054454700632543884407 : Int) * 1017300013595734137109576889242432868356987420698125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH4)) = q11EdgeS005G016082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082E0LogY ^ 2) 3 2 q11EdgeS005G016082E0LogH4 q11EdgeS005G016082E0LogH3 q11EdgeS005G016082E0LogH4_exact hBridge32
theorem q11EdgeS005G016082E0LogH2_exact : hsum (q11EdgeS005G016082E0LogY ^ 2) 2 4 = q11EdgeS005G016082E0LogH2 := by
  have hBridge1 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge8 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E0LogH2 = N3.frac (752200867956110764862171837675397732620584865726509312429487131904237395168) (3697670537197406692565889990539158757417969971606065950144135570901663078125) := by simp only [q11EdgeS005G016082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082E0LogH3 = N3.frac (148040619101306003786078286375054454700632543884407) (1017300013595734137109576889242432868356987420698125) := by simp only [q11EdgeS005G016082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1017300013595734137109576889242432868356987420698125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3697670537197406692565889990539158757417969971606065950144135570901663078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (85562736724043334474849 : Int) * (148040619101306003786078286375054454700632543884407 : Int) * (3697670537197406692565889990539158757417969971606065950144135570901663078125 : Int) = (12666760516629426348993839567565981136990871405296122400660017723904779543 : Int) * 3634788644234529284349025 * 1017300013595734137109576889242432868356987420698125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH3) = N3.frac (12666760516629426348993839567565981136990871405296122400660017723904779543) (3697670537197406692565889990539158757417969971606065950144135570901663078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3697670537197406692565889990539158757417969971606065950144135570901663078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3697670537197406692565889990539158757417969971606065950144135570901663078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3697670537197406692565889990539158757417969971606065950144135570901663078125 + (12666760516629426348993839567565981136990871405296122400660017723904779543 : Int) * 5) * (3697670537197406692565889990539158757417969971606065950144135570901663078125 : Int) = (752200867956110764862171837675397732620584865726509312429487131904237395168 : Int) * 5 * 3697670537197406692565889990539158757417969971606065950144135570901663078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH3)) = N3.frac (752200867956110764862171837675397732620584865726509312429487131904237395168) (3697670537197406692565889990539158757417969971606065950144135570901663078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3697670537197406692565889990539158757417969971606065950144135570901663078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3697670537197406692565889990539158757417969971606065950144135570901663078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (752200867956110764862171837675397732620584865726509312429487131904237395168 : Int) * 3697670537197406692565889990539158757417969971606065950144135570901663078125 = (752200867956110764862171837675397732620584865726509312429487131904237395168 : Int) * 3697670537197406692565889990539158757417969971606065950144135570901663078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH3)) = q11EdgeS005G016082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082E0LogY ^ 2) 2 3 q11EdgeS005G016082E0LogH3 q11EdgeS005G016082E0LogH2 q11EdgeS005G016082E0LogH3_exact hBridge32
theorem q11EdgeS005G016082E0LogH1_exact : hsum (q11EdgeS005G016082E0LogY ^ 2) 1 5 = q11EdgeS005G016082E0LogH1 := by
  have hBridge1 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge8 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E0LogH1 = N3.frac (13633331973211302226006913134312142156872672175862406605527037974217853272322265827467373567252967021) (40320752636177176371706436330623838585858140336842681085743156248981138332723170018767535805027734375) := by simp only [q11EdgeS005G016082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082E0LogH2 = N3.frac (752200867956110764862171837675397732620584865726509312429487131904237395168) (3697670537197406692565889990539158757417969971606065950144135570901663078125) := by simp only [q11EdgeS005G016082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3697670537197406692565889990539158757417969971606065950144135570901663078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13440250878725725457235478776874612861952713445614227028581052082993712777574390006255845268342578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (85562736724043334474849 : Int) * (752200867956110764862171837675397732620584865726509312429487131904237395168 : Int) * (13440250878725725457235478776874612861952713445614227028581052082993712777574390006255845268342578125 : Int) = (64360364828525589590478119145843098306652910082726525648661963741380164915958607070509432970129632 : Int) * 3634788644234529284349025 * 3697670537197406692565889990539158757417969971606065950144135570901663078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH2) = N3.frac (64360364828525589590478119145843098306652910082726525648661963741380164915958607070509432970129632) (13440250878725725457235478776874612861952713445614227028581052082993712777574390006255845268342578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13440250878725725457235478776874612861952713445614227028581052082993712777574390006255845268342578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40320752636177176371706436330623838585858140336842681085743156248981138332723170018767535805027734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13440250878725725457235478776874612861952713445614227028581052082993712777574390006255845268342578125 + (64360364828525589590478119145843098306652910082726525648661963741380164915958607070509432970129632 : Int) * 3) * (40320752636177176371706436330623838585858140336842681085743156248981138332723170018767535805027734375 : Int) = (13633331973211302226006913134312142156872672175862406605527037974217853272322265827467373567252967021 : Int) * 3 * 13440250878725725457235478776874612861952713445614227028581052082993712777574390006255845268342578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH2)) = N3.frac (13633331973211302226006913134312142156872672175862406605527037974217853272322265827467373567252967021) (40320752636177176371706436330623838585858140336842681085743156248981138332723170018767535805027734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40320752636177176371706436330623838585858140336842681085743156248981138332723170018767535805027734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40320752636177176371706436330623838585858140336842681085743156248981138332723170018767535805027734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13633331973211302226006913134312142156872672175862406605527037974217853272322265827467373567252967021 : Int) * 40320752636177176371706436330623838585858140336842681085743156248981138332723170018767535805027734375 = (13633331973211302226006913134312142156872672175862406605527037974217853272322265827467373567252967021 : Int) * 40320752636177176371706436330623838585858140336842681085743156248981138332723170018767535805027734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH2)) = q11EdgeS005G016082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082E0LogY ^ 2) 1 4 q11EdgeS005G016082E0LogH2 q11EdgeS005G016082E0LogH1 q11EdgeS005G016082E0LogH2_exact hBridge32
theorem q11EdgeS005G016082E0LogH0_exact : hsum (q11EdgeS005G016082E0LogY ^ 2) 0 6 = q11EdgeS005G016082E0LogH0 := by
  have hBridge1 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge8 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E0LogH0 = N3.frac (49241306334420540791502299961244496062003233167446622367211944562091988097717368103642825258359891188031730205924711547063068) (48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125) := by simp only [q11EdgeS005G016082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082E0LogH1 = N3.frac (13633331973211302226006913134312142156872672175862406605527037974217853272322265827467373567252967021) (40320752636177176371706436330623838585858140336842681085743156248981138332723170018767535805027734375) := by simp only [q11EdgeS005G016082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40320752636177176371706436330623838585858140336842681085743156248981138332723170018767535805027734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (85562736724043334474849 : Int) * (13633331973211302226006913134312142156872672175862406605527037974217853272322265827467373567252967021 : Int) * (48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 : Int) = (388835064765120288822175282344387634831958977952295878487549601671828100750551706183936371270315134066298596771130716984943 : Int) * 3634788644234529284349025 * 40320752636177176371706436330623838585858140336842681085743156248981138332723170018767535805027734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH1) = N3.frac (388835064765120288822175282344387634831958977952295878487549601671828100750551706183936371270315134066298596771130716984943) (48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 + (388835064765120288822175282344387634831958977952295878487549601671828100750551706183936371270315134066298596771130716984943 : Int) * 1) * (48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 : Int) = (49241306334420540791502299961244496062003233167446622367211944562091988097717368103642825258359891188031730205924711547063068 : Int) * 1 * 48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH1)) = N3.frac (49241306334420540791502299961244496062003233167446622367211944562091988097717368103642825258359891188031730205924711547063068) (48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49241306334420540791502299961244496062003233167446622367211944562091988097717368103642825258359891188031730205924711547063068 : Int) * 48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 = (49241306334420540791502299961244496062003233167446622367211944562091988097717368103642825258359891188031730205924711547063068 : Int) * 48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082E0LogY ^ 2) * q11EdgeS005G016082E0LogH1)) = q11EdgeS005G016082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082E0LogY ^ 2) 0 5 q11EdgeS005G016082E0LogH1 q11EdgeS005G016082E0LogH0 q11EdgeS005G016082E0LogH1_exact hBridge32
theorem q11EdgeS005G016082E0LogP0_exact : (q11EdgeS005G016082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082E0LogP0 := by
  have hBridge1 : q11EdgeS005G016082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082E0LogP1_exact : (q11EdgeS005G016082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082E0LogP1 := by
  have hBridge1 : q11EdgeS005G016082E0LogP1 = N3.frac (85562736724043334474849) (3634788644234529284349025) := by simp only [q11EdgeS005G016082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge10 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (85562736724043334474849 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1 * 3634788644234529284349025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E0LogP0 * (q11EdgeS005G016082E0LogY ^ 2)) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (85562736724043334474849 : Int) * 3634788644234529284349025 = (85562736724043334474849 : Int) * 3634788644234529284349025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082E0LogP0 * (q11EdgeS005G016082E0LogY ^ 2)) = q11EdgeS005G016082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E0LogY ^ 2) 0 q11EdgeS005G016082E0LogP0 q11EdgeS005G016082E0LogP1 q11EdgeS005G016082E0LogP0_exact hBridge19
theorem q11EdgeS005G016082E0LogP2_exact : (q11EdgeS005G016082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082E0LogP2 := by
  have hBridge1 : q11EdgeS005G016082E0LogP2 = N3.frac (7320981915707953884701157451186062438613572801) (13211688488256287494929569990161465822818018450625) := by simp only [q11EdgeS005G016082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E0LogP1 = N3.frac (85562736724043334474849) (3634788644234529284349025) := by simp only [q11EdgeS005G016082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge10 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge9.trans hBridge8
  have hInt11 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13211688488256287494929569990161465822818018450625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (85562736724043334474849 : Int) * (85562736724043334474849 : Int) * (13211688488256287494929569990161465822818018450625 : Int) = (7320981915707953884701157451186062438613572801 : Int) * 3634788644234529284349025 * 3634788644234529284349025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E0LogP1 * (q11EdgeS005G016082E0LogY ^ 2)) = N3.frac (7320981915707953884701157451186062438613572801) (13211688488256287494929569990161465822818018450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13211688488256287494929569990161465822818018450625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13211688488256287494929569990161465822818018450625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7320981915707953884701157451186062438613572801 : Int) * 13211688488256287494929569990161465822818018450625 = (7320981915707953884701157451186062438613572801 : Int) * 13211688488256287494929569990161465822818018450625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082E0LogP1 * (q11EdgeS005G016082E0LogY ^ 2)) = q11EdgeS005G016082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E0LogY ^ 2) 1 q11EdgeS005G016082E0LogP1 q11EdgeS005G016082E0LogP2 q11EdgeS005G016082E0LogP1_exact hBridge19
theorem q11EdgeS005G016082E0LogP3_exact : (q11EdgeS005G016082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082E0LogP3 := by
  have hBridge1 : q11EdgeS005G016082E0LogP3 = N3.frac (626403248215202069216114416579549776126768152512935687400974964982049) (48021695288278008994362207669339724122311298332546311040832929492229390625) := by simp only [q11EdgeS005G016082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E0LogP2 = N3.frac (7320981915707953884701157451186062438613572801) (13211688488256287494929569990161465822818018450625) := by simp only [q11EdgeS005G016082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge10 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge9.trans hBridge8
  have hInt11 : (13211688488256287494929569990161465822818018450625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (48021695288278008994362207669339724122311298332546311040832929492229390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7320981915707953884701157451186062438613572801 : Int) * (85562736724043334474849 : Int) * (48021695288278008994362207669339724122311298332546311040832929492229390625 : Int) = (626403248215202069216114416579549776126768152512935687400974964982049 : Int) * 13211688488256287494929569990161465822818018450625 * 3634788644234529284349025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E0LogP2 * (q11EdgeS005G016082E0LogY ^ 2)) = N3.frac (626403248215202069216114416579549776126768152512935687400974964982049) (48021695288278008994362207669339724122311298332546311040832929492229390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48021695288278008994362207669339724122311298332546311040832929492229390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (48021695288278008994362207669339724122311298332546311040832929492229390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (626403248215202069216114416579549776126768152512935687400974964982049 : Int) * 48021695288278008994362207669339724122311298332546311040832929492229390625 = (626403248215202069216114416579549776126768152512935687400974964982049 : Int) * 48021695288278008994362207669339724122311298332546311040832929492229390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082E0LogP2 * (q11EdgeS005G016082E0LogY ^ 2)) = q11EdgeS005G016082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E0LogY ^ 2) 2 q11EdgeS005G016082E0LogP2 q11EdgeS005G016082E0LogP3 q11EdgeS005G016082E0LogP2_exact hBridge19
theorem q11EdgeS005G016082E0LogP4_exact : (q11EdgeS005G016082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082E0LogP4 := by
  have hBridge1 : q11EdgeS005G016082E0LogP4 = N3.frac (53596776210122902398603536462264776564518576690833504240574310757367010048865569258126985601) (174548712710723707236824399699670296908476797994989961410143533545372893215251818263062925562890625) := by simp only [q11EdgeS005G016082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E0LogP3 = N3.frac (626403248215202069216114416579549776126768152512935687400974964982049) (48021695288278008994362207669339724122311298332546311040832929492229390625) := by simp only [q11EdgeS005G016082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge10 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge9.trans hBridge8
  have hInt11 : (48021695288278008994362207669339724122311298332546311040832929492229390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (174548712710723707236824399699670296908476797994989961410143533545372893215251818263062925562890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (626403248215202069216114416579549776126768152512935687400974964982049 : Int) * (85562736724043334474849 : Int) * (174548712710723707236824399699670296908476797994989961410143533545372893215251818263062925562890625 : Int) = (53596776210122902398603536462264776564518576690833504240574310757367010048865569258126985601 : Int) * 48021695288278008994362207669339724122311298332546311040832929492229390625 * 3634788644234529284349025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E0LogP3 * (q11EdgeS005G016082E0LogY ^ 2)) = N3.frac (53596776210122902398603536462264776564518576690833504240574310757367010048865569258126985601) (174548712710723707236824399699670296908476797994989961410143533545372893215251818263062925562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (174548712710723707236824399699670296908476797994989961410143533545372893215251818263062925562890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (174548712710723707236824399699670296908476797994989961410143533545372893215251818263062925562890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53596776210122902398603536462264776564518576690833504240574310757367010048865569258126985601 : Int) * 174548712710723707236824399699670296908476797994989961410143533545372893215251818263062925562890625 = (53596776210122902398603536462264776564518576690833504240574310757367010048865569258126985601 : Int) * 174548712710723707236824399699670296908476797994989961410143533545372893215251818263062925562890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082E0LogP3 * (q11EdgeS005G016082E0LogY ^ 2)) = q11EdgeS005G016082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E0LogY ^ 2) 3 q11EdgeS005G016082E0LogP3 q11EdgeS005G016082E0LogP4 q11EdgeS005G016082E0LogP3_exact hBridge19
theorem q11EdgeS005G016082E0LogP5_exact : (q11EdgeS005G016082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082E0LogP5 := by
  have hBridge1 : q11EdgeS005G016082E0LogP5 = N3.frac (4585886852124214989765127548029286604692134644602604002341999512028714226568977708139932161610100282570374719649249) (634447678826693772762079541284416992560665898564861382970446687797664415545023589577388167364799689012538072846150400390625) := by simp only [q11EdgeS005G016082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E0LogP4 = N3.frac (53596776210122902398603536462264776564518576690833504240574310757367010048865569258126985601) (174548712710723707236824399699670296908476797994989961410143533545372893215251818263062925562890625) := by simp only [q11EdgeS005G016082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge10 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge9.trans hBridge8
  have hInt11 : (174548712710723707236824399699670296908476797994989961410143533545372893215251818263062925562890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (634447678826693772762079541284416992560665898564861382970446687797664415545023589577388167364799689012538072846150400390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53596776210122902398603536462264776564518576690833504240574310757367010048865569258126985601 : Int) * (85562736724043334474849 : Int) * (634447678826693772762079541284416992560665898564861382970446687797664415545023589577388167364799689012538072846150400390625 : Int) = (4585886852124214989765127548029286604692134644602604002341999512028714226568977708139932161610100282570374719649249 : Int) * 174548712710723707236824399699670296908476797994989961410143533545372893215251818263062925562890625 * 3634788644234529284349025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E0LogP4 * (q11EdgeS005G016082E0LogY ^ 2)) = N3.frac (4585886852124214989765127548029286604692134644602604002341999512028714226568977708139932161610100282570374719649249) (634447678826693772762079541284416992560665898564861382970446687797664415545023589577388167364799689012538072846150400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (634447678826693772762079541284416992560665898564861382970446687797664415545023589577388167364799689012538072846150400390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (634447678826693772762079541284416992560665898564861382970446687797664415545023589577388167364799689012538072846150400390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4585886852124214989765127548029286604692134644602604002341999512028714226568977708139932161610100282570374719649249 : Int) * 634447678826693772762079541284416992560665898564861382970446687797664415545023589577388167364799689012538072846150400390625 = (4585886852124214989765127548029286604692134644602604002341999512028714226568977708139932161610100282570374719649249 : Int) * 634447678826693772762079541284416992560665898564861382970446687797664415545023589577388167364799689012538072846150400390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082E0LogP4 * (q11EdgeS005G016082E0LogY ^ 2)) = q11EdgeS005G016082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E0LogY ^ 2) 4 q11EdgeS005G016082E0LogP4 q11EdgeS005G016082E0LogP5 q11EdgeS005G016082E0LogP4_exact hBridge19
theorem q11EdgeS005G016082E0LogP6_exact : (q11EdgeS005G016082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082E0LogP6 := by
  have hBridge1 : q11EdgeS005G016082E0LogP6 = N3.frac (392381029374556054312901699565007360510960331829578357771361836752188742611105104057018989147122261969636837233413415507681421806892238401) (2306083218360222329373247782200964069926908458701093992837234591368273386386566741566639944779841882791891503780864667160845510497554245058837890625) := by simp only [q11EdgeS005G016082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E0LogP5 = N3.frac (4585886852124214989765127548029286604692134644602604002341999512028714226568977708139932161610100282570374719649249) (634447678826693772762079541284416992560665898564861382970446687797664415545023589577388167364799689012538072846150400390625) := by simp only [q11EdgeS005G016082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge10 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge9.trans hBridge8
  have hInt11 : (634447678826693772762079541284416992560665898564861382970446687797664415545023589577388167364799689012538072846150400390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2306083218360222329373247782200964069926908458701093992837234591368273386386566741566639944779841882791891503780864667160845510497554245058837890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4585886852124214989765127548029286604692134644602604002341999512028714226568977708139932161610100282570374719649249 : Int) * (85562736724043334474849 : Int) * (2306083218360222329373247782200964069926908458701093992837234591368273386386566741566639944779841882791891503780864667160845510497554245058837890625 : Int) = (392381029374556054312901699565007360510960331829578357771361836752188742611105104057018989147122261969636837233413415507681421806892238401 : Int) * 634447678826693772762079541284416992560665898564861382970446687797664415545023589577388167364799689012538072846150400390625 * 3634788644234529284349025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E0LogP5 * (q11EdgeS005G016082E0LogY ^ 2)) = N3.frac (392381029374556054312901699565007360510960331829578357771361836752188742611105104057018989147122261969636837233413415507681421806892238401) (2306083218360222329373247782200964069926908458701093992837234591368273386386566741566639944779841882791891503780864667160845510497554245058837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2306083218360222329373247782200964069926908458701093992837234591368273386386566741566639944779841882791891503780864667160845510497554245058837890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2306083218360222329373247782200964069926908458701093992837234591368273386386566741566639944779841882791891503780864667160845510497554245058837890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (392381029374556054312901699565007360510960331829578357771361836752188742611105104057018989147122261969636837233413415507681421806892238401 : Int) * 2306083218360222329373247782200964069926908458701093992837234591368273386386566741566639944779841882791891503780864667160845510497554245058837890625 = (392381029374556054312901699565007360510960331829578357771361836752188742611105104057018989147122261969636837233413415507681421806892238401 : Int) * 2306083218360222329373247782200964069926908458701093992837234591368273386386566741566639944779841882791891503780864667160845510497554245058837890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082E0LogP5 * (q11EdgeS005G016082E0LogY ^ 2)) = q11EdgeS005G016082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E0LogY ^ 2) 5 q11EdgeS005G016082E0LogP5 q11EdgeS005G016082E0LogP6 q11EdgeS005G016082E0LogP5_exact hBridge19
def q11EdgeS005G016082E0LogPositive : QI := ⟨((422047683391 : Rat) / 1099511627776), ((422047683511 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082E0LogPositive_exact : logPos q11EdgeS005G016082E0LogArgument q11EdgeS005G016082E0LogK = q11EdgeS005G016082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082E0LogArgument q11EdgeS005G016082E0LogK q11EdgeS005G016082E0LogDown q11EdgeS005G016082E0LogUp q11EdgeS005G016082E0LogY q11EdgeS005G016082E0LogH0 q11EdgeS005G016082E0LogP6 q11EdgeS005G016082E0LogPositive
    q11EdgeS005G016082E0LogDown_exact q11EdgeS005G016082E0LogUp_exact q11EdgeS005G016082E0LogY_exact q11EdgeS005G016082E0LogH0_exact q11EdgeS005G016082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082E0LogDown = N3.frac (807000539569) (1099511627776) := by simp only [q11EdgeS005G016082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082E0LogUp = N3.frac (403500269785) (549755813888) := by simp only [q11EdgeS005G016082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082E0LogY = N3.frac (-292511088207) (1906512167345) := by simp only [q11EdgeS005G016082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082E0LogH0 = N3.frac (49241306334420540791502299961244496062003233167446622367211944562091988097717368103642825258359891188031730205924711547063068) (48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125) := by simp only [q11EdgeS005G016082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082E0LogP6 = N3.frac (392381029374556054312901699565007360510960331829578357771361836752188742611105104057018989147122261969636837233413415507681421806892238401) (2306083218360222329373247782200964069926908458701093992837234591368273386386566741566639944779841882791891503780864667160845510497554245058837890625) := by simp only [q11EdgeS005G016082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (807000539569 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1906512167345 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-292511088207 : Int) * 1 < (0 : Int) * 1906512167345 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G016082E0LogY) = N3.frac (292511088207) (1906512167345) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-292511088207) (1906512167345))
  have hInt18 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-292511088207 : Int) * (49241306334420540791502299961244496062003233167446622367211944562091988097717368103642825258359891188031730205924711547063068 : Int) * (93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125 : Int) = (-14403628100615594647695770860006961469085891878162166956219752260466083518899399196720554777170797695453271456980069573343996515540039076 : Int) * 1906512167345 * 48852471269655420502680124678900108427171274189494326488724394960420159996966816397458888887089576053965431609153580830078125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogH0) = N3.frac (-14403628100615594647695770860006961469085891878162166956219752260466083518899399196720554777170797695453271456980069573343996515540039076) (93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-14403628100615594647695770860006961469085891878162166956219752260466083518899399196720554777170797695453271456980069573343996515540039076 : Int) * (93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125 : Int) = (-28807256201231189295391541720013922938171783756324333912439504520932167037798798393441109554341595390906542913960139146687993031080078152 : Int) * 1 * 93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogH0)) = N3.frac (-28807256201231189295391541720013922938171783756324333912439504520932167037798798393441109554341595390906542913960139146687993031080078152) (93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2306083218360222329373247782200964069926908458701093992837234591368273386386566741566639944779841882791891503780864667160845510497554245058837890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4396575714713880370109455084705674523304822381333636131806676026605732322950335976457709221871467466827974530465347558526955621941405093068830283902476806640625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (292511088207 : Int) * (392381029374556054312901699565007360510960331829578357771361836752188742611105104057018989147122261969636837233413415507681421806892238401 : Int) * (4396575714713880370109455084705674523304822381333636131806676026605732322950335976457709221871467466827974530465347558526955621941405093068830283902476806640625 : Int) = (114775801894134224044587071819580081561025766214079784701677026168733015690229384590570595091887855671213802451739493431264542060211028867458583637007 : Int) * 1906512167345 * 2306083218360222329373247782200964069926908458701093992837234591368273386386566741566639944779841882791891503780864667160845510497554245058837890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G016082E0LogY) * q11EdgeS005G016082E0LogP6) = N3.frac (114775801894134224044587071819580081561025766214079784701677026168733015690229384590570595091887855671213802451739493431264542060211028867458583637007) (4396575714713880370109455084705674523304822381333636131806676026605732322950335976457709221871467466827974530465347558526955621941405093068830283902476806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1906512167345 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-292511088207 : Int) * (-292511088207 : Int) * (3634788644234529284349025 : Int) = (85562736724043334474849 : Int) * 1906512167345 * 1906512167345 := by decide +kernel
  have hBridge37 : (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) = N3.frac (85562736724043334474849) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G016082E0LogY ^ 2) = (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogY) := pow_two q11EdgeS005G016082E0LogY
  have hBridge39 : (q11EdgeS005G016082E0LogY ^ 2) = N3.frac (85562736724043334474849) (3634788644234529284349025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3634788644234529284349025 - (85562736724043334474849 : Int) * 1) * (3634788644234529284349025 : Int) = (3549225907510485949874176 : Int) * 1 * 3634788644234529284349025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G016082E0LogY ^ 2)) = N3.frac (3549225907510485949874176) (3634788644234529284349025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4396575714713880370109455084705674523304822381333636131806676026605732322950335976457709221871467466827974530465347558526955621941405093068830283902476806640625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3634788644234529284349025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4293080549744086391788142844464419597030408588139223555073453524141970744729890057557666847470277102207130805300337619751306249037787461511306595532800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3549225907510485949874176 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (114775801894134224044587071819580081561025766214079784701677026168733015690229384590570595091887855671213802451739493431264542060211028867458583637007 : Int) * 3634788644234529284349025 * (4293080549744086391788142844464419597030408588139223555073453524141970744729890057557666847470277102207130805300337619751306249037787461511306595532800000000000 : Int) = (114775801894134224044587071819580081561025766214079784701677026168733015690229384590570595091887855671213802451739493431264542060211028867458583637007 : Int) * 4396575714713880370109455084705674523304822381333636131806676026605732322950335976457709221871467466827974530465347558526955621941405093068830283902476806640625 * (3549225907510485949874176 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G016082E0LogY) * q11EdgeS005G016082E0LogP6) / ((1 : Rat) - (q11EdgeS005G016082E0LogY ^ 2))) = N3.frac (114775801894134224044587071819580081561025766214079784701677026168733015690229384590570595091887855671213802451739493431264542060211028867458583637007) (4293080549744086391788142844464419597030408588139223555073453524141970744729890057557666847470277102207130805300337619751306249037787461511306595532800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4293080549744086391788142844464419597030408588139223555073453524141970744729890057557666847470277102207130805300337619751306249037787461511306595532800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2146540274872043195894071422232209798515204294069611777536726762070985372364945028778833423735138551103565402650168809875653124518893730755653297766400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (114775801894134224044587071819580081561025766214079784701677026168733015690229384590570595091887855671213802451739493431264542060211028867458583637007 : Int) * (2146540274872043195894071422232209798515204294069611777536726762070985372364945028778833423735138551103565402650168809875653124518893730755653297766400000000000 : Int) = (114775801894134224044587071819580081561025766214079784701677026168733015690229384590570595091887855671213802451739493431264542060211028867458583637007 : Int) * 1 * 4293080549744086391788142844464419597030408588139223555073453524141970744729890057557666847470277102207130805300337619751306249037787461511306595532800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G016082E0LogY) * q11EdgeS005G016082E0LogP6) / ((1 : Rat) - (q11EdgeS005G016082E0LogY ^ 2)))) = N3.frac (114775801894134224044587071819580081561025766214079784701677026168733015690229384590570595091887855671213802451739493431264542060211028867458583637007) (2146540274872043195894071422232209798515204294069611777536726762070985372364945028778833423735138551103565402650168809875653124518893730755653297766400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G016082E0LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G016082E0LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G016082E0LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G016082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((403500269785 : Int) * 1099511627776 - (807000539569 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G016082E0LogUp - q11EdgeS005G016082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (807000539569 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (807000539569 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (807000539569 : Int) = (1 : Int) * 1099511627776 * (807000539569 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082E0LogUp - q11EdgeS005G016082E0LogDown) / q11EdgeS005G016082E0LogDown) = N3.frac (1) (807000539569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2146540274872043195894071422232209798515204294069611777536726762070985372364945028778833423735138551103565402650168809875653124518893730755653297766400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (4722388604718495030966957128910861556733449446953145910580798876556167819202879063313433532217304812427843885830371381726436873941566207662437255086080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-28807256201231189295391541720013922938171783756324333912439504520932167037798798393441109554341595390906542913960139146687993031080078152 : Int) * 2146540274872043195894071422232209798515204294069611777536726762070985372364945028778833423735138551103565402650168809875653124518893730755653297766400000000000 - (114775801894134224044587071819580081561025766214079784701677026168733015690229384590570595091887855671213802451739493431264542060211028867458583637007 : Int) * 93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125) * (4722388604718495030966957128910861556733449446953145910580798876556167819202879063313433532217304812427843885830371381726436873941566207662437255086080000000000 : Int) = (-1460620857876818791149652238814789048401125468624092163825521649229249676612719884096773237963036412915911941121122777492872359128324256771528649942056664667169 : Int) * 93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125 * 2146540274872043195894071422232209798515204294069611777536726762070985372364945028778833423735138551103565402650168809875653124518893730755653297766400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082E0LogY) * q11EdgeS005G016082E0LogP6) / ((1 : Rat) - (q11EdgeS005G016082E0LogY ^ 2))))) = N3.frac (-1460620857876818791149652238814789048401125468624092163825521649229249676612719884096773237963036412915911941121122777492872359128324256771528649942056664667169) (4722388604718495030966957128910861556733449446953145910580798876556167819202879063313433532217304812427843885830371381726436873941566207662437255086080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G016082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4722388604718495030966957128910861556733449446953145910580798876556167819202879063313433532217304812427843885830371381726436873941566207662437255086080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (230585381089770265183933453560100661949875461277009077665078070144344131797015579263351246690298086544328314737811102623361175485428037483517444096000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1460620857876818791149652238814789048401125468624092163825521649229249676612719884096773237963036412915911941121122777492872359128324256771528649942056664667169 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4722388604718495030966957128910861556733449446953145910580798876556167819202879063313433532217304812427843885830371381726436873941566207662437255086080000000000) * (230585381089770265183933453560100661949875461277009077665078070144344131797015579263351246690298086544328314737811102623361175485428037483517444096000000000000000000000 : Int) = (88510228954698246184839813211330122913576238173886824540527249463112294921230222823403755000737267454539012846638344518602041836382781244194953118893312972400108523907 : Int) * 4722388604718495030966957128910861556733449446953145910580798876556167819202879063313433532217304812427843885830371381726436873941566207662437255086080000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082E0LogY) * q11EdgeS005G016082E0LogP6) / ((1 : Rat) - (q11EdgeS005G016082E0LogY ^ 2))))) + ((q11EdgeS005G016082E0LogK : Rat) * L2.lo)) = N3.frac (88510228954698246184839813211330122913576238173886824540527249463112294921230222823403755000737267454539012846638344518602041836382781244194953118893312972400108523907) (230585381089770265183933453560100661949875461277009077665078070144344131797015579263351246690298086544328314737811102623361175485428037483517444096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2146540274872043195894071422232209798515204294069611777536726762070985372364945028778833423735138551103565402650168809875653124518893730755653297766400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (23611943023592475154834785644554307783667247234765729552903994382780839096014395316567167661086524062139219429151856908632184369707831038312186275430400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-28807256201231189295391541720013922938171783756324333912439504520932167037798798393441109554341595390906542913960139146687993031080078152 : Int) * 2146540274872043195894071422232209798515204294069611777536726762070985372364945028778833423735138551103565402650168809875653124518893730755653297766400000000000 + (114775801894134224044587071819580081561025766214079784701677026168733015690229384590570595091887855671213802451739493431264542060211028867458583637007 : Int) * 93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125) * (23611943023592475154834785644554307783667247234765729552903994382780839096014395316567167661086524062139219429151856908632184369707831038312186275430400000000000 : Int) = (-7303104286859026314077308265093029661974865548777893962417852982709353807351473075298819728822628972558026880838910233526092940153801358533000614626194483321691 : Int) * 93137830880470099673892033882824667908241805042538086623598989940364434727648873755964031202660682631802847698875764329319890259423828125 * 2146540274872043195894071422232209798515204294069611777536726762070985372364945028778833423735138551103565402650168809875653124518893730755653297766400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082E0LogY) * q11EdgeS005G016082E0LogP6) / ((1 : Rat) - (q11EdgeS005G016082E0LogY ^ 2))))) = N3.frac (-7303104286859026314077308265093029661974865548777893962417852982709353807351473075298819728822628972558026880838910233526092940153801358533000614626194483321691) (23611943023592475154834785644554307783667247234765729552903994382780839096014395316567167661086524062139219429151856908632184369707831038312186275430400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23611943023592475154834785644554307783667247234765729552903994382780839096014395316567167661086524062139219429151856908632184369707831038312186275430400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (807000539569 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (23611943023592475154834785644554307783667247234765729552903994382780839096014395316567167661086524062139219429151856908632184369707831038312186275430400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-7303104286859026314077308265093029661974865548777893962417852982709353807351473075298819728822628972558026880838910233526092940153801358533000614626194483321691 : Int) * 807000539569 + (1 : Int) * 23611943023592475154834785644554307783667247234765729552903994382780839096014395316567167661086524062139219429151856908632184369707831038312186275430400000000000) * (23611943023592475154834785644554307783667247234765729552903994382780839096014395316567167661086524062139219429151856908632184369707831038312186275430400000000000 : Int) = (-7303104286829767420351904985498590234276641578417723226398271983696213859567244632786232495560688075719242794523856267600692052290108024400956963144594483321691 : Int) * 23611943023592475154834785644554307783667247234765729552903994382780839096014395316567167661086524062139219429151856908632184369707831038312186275430400000000000 * 807000539569 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082E0LogY) * q11EdgeS005G016082E0LogP6) / ((1 : Rat) - (q11EdgeS005G016082E0LogY ^ 2))))) + ((q11EdgeS005G016082E0LogUp - q11EdgeS005G016082E0LogDown) / q11EdgeS005G016082E0LogDown)) = N3.frac (-7303104286829767420351904985498590234276641578417723226398271983696213859567244632786232495560688075719242794523856267600692052290108024400956963144594483321691) (23611943023592475154834785644554307783667247234765729552903994382780839096014395316567167661086524062139219429151856908632184369707831038312186275430400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G016082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23611943023592475154834785644554307783667247234765729552903994382780839096014395316567167661086524062139219429151856908632184369707831038312186275430400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (230585381089770265183933453560100661949875461277009077665078070144344131797015579263351246690298086544328314737811102623361175485428037483517444096000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7303104286829767420351904985498590234276641578417723226398271983696213859567244632786232495560688075719242794523856267600692052290108024400956963144594483321691 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 23611943023592475154834785644554307783667247234765729552903994382780839096014395316567167661086524062139219429151856908632184369707831038312186275430400000000000) * (230585381089770265183933453560100661949875461277009077665078070144344131797015579263351246690298086544328314737811102623361175485428037483517444096000000000000000000000 : Int) = (88510228979642841257300439691788594426113548235872097006474549362377922392414390617157803177988325893766396428111431861627519988537714021200016311621796088146848624253 : Int) * 23611943023592475154834785644554307783667247234765729552903994382780839096014395316567167661086524062139219429151856908632184369707831038312186275430400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082E0LogY) * q11EdgeS005G016082E0LogP6) / ((1 : Rat) - (q11EdgeS005G016082E0LogY ^ 2))))) + ((q11EdgeS005G016082E0LogUp - q11EdgeS005G016082E0LogDown) / q11EdgeS005G016082E0LogDown)) + ((q11EdgeS005G016082E0LogK : Rat) * L2.hi)) = N3.frac (88510228979642841257300439691788594426113548235872097006474549362377922392414390617157803177988325893766396428111431861627519988537714021200016311621796088146848624253) (230585381089770265183933453560100661949875461277009077665078070144344131797015579263351246690298086544328314737811102623361175485428037483517444096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (230585381089770265183933453560100661949875461277009077665078070144344131797015579263351246690298086544328314737811102623361175485428037483517444096000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (422047683391 : Int) * 230585381089770265183933453560100661949875461277009077665078070144344131797015579263351246690298086544328314737811102623361175485428037483517444096000000000000000000000 ≤ (88510228954698246184839813211330122913576238173886824540527249463112294921230222823403755000737267454539012846638344518602041836382781244194953118893312972400108523907 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (88510228954698246184839813211330122913576238173886824540527249463112294921230222823403755000737267454539012846638344518602041836382781244194953118893312972400108523907 : Int) * 1099511627776 < ((422047683391 : Int)+1) * 230585381089770265183933453560100661949875461277009077665078070144344131797015579263351246690298086544328314737811102623361175485428037483517444096000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082E0LogY) * q11EdgeS005G016082E0LogP6) / ((1 : Rat) - (q11EdgeS005G016082E0LogY ^ 2))))) + ((q11EdgeS005G016082E0LogK : Rat) * L2.lo))) = N3.frac (422047683391) 1099511627776 := root129_rdn_cert (422047683391 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (230585381089770265183933453560100661949875461277009077665078070144344131797015579263351246690298086544328314737811102623361175485428037483517444096000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((422047683511 : Int)-1) * 230585381089770265183933453560100661949875461277009077665078070144344131797015579263351246690298086544328314737811102623361175485428037483517444096000000000000000000000 < (88510228979642841257300439691788594426113548235872097006474549362377922392414390617157803177988325893766396428111431861627519988537714021200016311621796088146848624253 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (88510228979642841257300439691788594426113548235872097006474549362377922392414390617157803177988325893766396428111431861627519988537714021200016311621796088146848624253 : Int) * 1099511627776 ≤ (422047683511 : Int) * 230585381089770265183933453560100661949875461277009077665078070144344131797015579263351246690298086544328314737811102623361175485428037483517444096000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082E0LogY) * q11EdgeS005G016082E0LogP6) / ((1 : Rat) - (q11EdgeS005G016082E0LogY ^ 2))))) + ((q11EdgeS005G016082E0LogUp - q11EdgeS005G016082E0LogDown) / q11EdgeS005G016082E0LogDown)) + ((q11EdgeS005G016082E0LogK : Rat) * L2.hi))) = N3.frac (422047683511) 1099511627776 := root129_rup_cert (422047683511 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G016082E0LogPositive.lo = N3.frac (422047683391) (1099511627776) := by simp only [q11EdgeS005G016082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G016082E0LogPositive.hi = N3.frac (422047683511) (1099511627776) := by simp only [q11EdgeS005G016082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (422047683391 : Int) * 1099511627776 = (422047683391 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082E0LogY) * q11EdgeS005G016082E0LogP6) / ((1 : Rat) - (q11EdgeS005G016082E0LogY ^ 2))))) + ((q11EdgeS005G016082E0LogK : Rat) * L2.lo))) = q11EdgeS005G016082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (422047683511 : Int) * 1099511627776 = (422047683511 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G016082E0LogY * q11EdgeS005G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082E0LogY) * q11EdgeS005G016082E0LogP6) / ((1 : Rat) - (q11EdgeS005G016082E0LogY ^ 2))))) + ((q11EdgeS005G016082E0LogUp - q11EdgeS005G016082E0LogDown) / q11EdgeS005G016082E0LogDown)) + ((q11EdgeS005G016082E0LogK : Rat) * L2.hi))) = q11EdgeS005G016082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G016082E0LogValue : QI := ⟨((422047683391 : Rat) / 1099511627776), ((422047683511 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082E0LogValue_exact : logI q11EdgeS005G016082E0LogArgument = q11EdgeS005G016082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082E0LogArgument q11EdgeS005G016082E0LogK q11EdgeS005G016082E0LogPositive q11EdgeS005G016082E0LogValue q11EdgeS005G016082E0LogK_exact q11EdgeS005G016082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082E0LogArgument = N3.frac (41497545302614146106071204622274464273441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28269518635485465554585214488736025000000 < (41497545302614146106071204622274464273441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082E0LogPositive.lo = N3.frac (422047683391) (1099511627776) := by simp only [q11EdgeS005G016082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082E0LogPositive.hi = N3.frac (422047683511) (1099511627776) := by simp only [q11EdgeS005G016082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082E0LogValue.lo = N3.frac (422047683391) (1099511627776) := by simp only [q11EdgeS005G016082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082E0LogValue.hi = N3.frac (422047683511) (1099511627776) := by simp only [q11EdgeS005G016082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (422047683391 : Int) * 1099511627776 = (422047683391 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082E0LogPositive.lo = q11EdgeS005G016082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (422047683511 : Int) * 1099511627776 = (422047683511 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082E0LogPositive.hi = q11EdgeS005G016082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082E0AtanMagnitude : Rat := ((102576060283644899729 : Rat) / 175999139655000000000)
def q11EdgeS005G016082E0AtanReduced : Rat := ((102576060283644899729 : Rat) / 175999139655000000000)
def q11EdgeS005G016082E0AtanRatio : Rat := ((29152980912289799458 : Rat) / 454574339593644899729)
def q11EdgeS005G016082E0AtanDown : Rat := ((70514410307 : Rat) / 1099511627776)
def q11EdgeS005G016082E0AtanUp : Rat := ((17628602577 : Rat) / 274877906944)
def q11EdgeS005G016082E0AtanIndex : Nat := 2
theorem q11EdgeS005G016082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082E0AtanArgument = q11EdgeS005G016082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082E0AtanArgument = N3.frac (102576060283644899729) (175999139655000000000) := by simp only [q11EdgeS005G016082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 175999139655000000000 ≤ (102576060283644899729 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G016082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082E0AtanMagnitude = N3.frac (102576060283644899729) (175999139655000000000) := by simp only [q11EdgeS005G016082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (102576060283644899729 : Int) * 175999139655000000000 = (102576060283644899729 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082E0AtanArgument = q11EdgeS005G016082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082E0AtanMagnitude = q11EdgeS005G016082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G016082E0AtanMagnitude = N3.frac (102576060283644899729) (175999139655000000000) := by simp only [q11EdgeS005G016082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (102576060283644899729 : Int) * 1 ≤ (1 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082E0AtanReduced = N3.frac (102576060283644899729) (175999139655000000000) := by simp only [q11EdgeS005G016082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (102576060283644899729 : Int) * 175999139655000000000 = (102576060283644899729 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082E0AtanMagnitude = q11EdgeS005G016082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082E0AtanIndex_exact : atIdx q11EdgeS005G016082E0AtanReduced = q11EdgeS005G016082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G016082E0AtanReduced = N3.frac (102576060283644899729) (175999139655000000000) := by simp only [q11EdgeS005G016082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 175999139655000000000 ≤ (102576060283644899729 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 175999139655000000000 ≤ (102576060283644899729 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (102576060283644899729 : Int) * 8 < (5 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G016082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G016082E0AtanIndex]
theorem q11EdgeS005G016082E0AtanRatio_exact : (q11EdgeS005G016082E0AtanReduced - (q11EdgeS005G016082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082E0AtanReduced * ((q11EdgeS005G016082E0AtanIndex : Rat) / 4)) = q11EdgeS005G016082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G016082E0AtanReduced = N3.frac (102576060283644899729) (175999139655000000000) := by simp only [q11EdgeS005G016082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G016082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G016082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G016082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((102576060283644899729 : Int) * 2 - (1 : Int) * 175999139655000000000) * (175999139655000000000 : Int) = (14576490456144899729 : Int) * 175999139655000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082E0AtanReduced - ((q11EdgeS005G016082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (14576490456144899729) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (102576060283644899729 : Int) * (1 : Int) * (351998279310000000000 : Int) = (102576060283644899729 : Int) * 175999139655000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082E0AtanReduced * ((q11EdgeS005G016082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (102576060283644899729) (351998279310000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 351998279310000000000 + (102576060283644899729 : Int) * 1) * (351998279310000000000 : Int) = (454574339593644899729 : Int) * 1 * 351998279310000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082E0AtanReduced * ((q11EdgeS005G016082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (454574339593644899729) (351998279310000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (454574339593644899729 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (454574339593644899729 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (14576490456144899729 : Int) * 351998279310000000000 * (454574339593644899729 : Int) = (29152980912289799458 : Int) * 175999139655000000000 * (454574339593644899729 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082E0AtanReduced - ((q11EdgeS005G016082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082E0AtanReduced * ((q11EdgeS005G016082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29152980912289799458) (454574339593644899729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082E0AtanRatio = N3.frac (29152980912289799458) (454574339593644899729) := by simp only [q11EdgeS005G016082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (454574339593644899729 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (454574339593644899729 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (29152980912289799458 : Int) * 454574339593644899729 = (29152980912289799458 : Int) * 454574339593644899729 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082E0AtanReduced - ((q11EdgeS005G016082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082E0AtanReduced * ((q11EdgeS005G016082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082E0AtanDown_exact : rdn q11EdgeS005G016082E0AtanRatio = q11EdgeS005G016082E0AtanDown := by
  have hBridge1 : q11EdgeS005G016082E0AtanRatio = N3.frac (29152980912289799458) (454574339593644899729) := by simp only [q11EdgeS005G016082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (454574339593644899729 : Nat) := by decide +kernel
  have hInt3 : (70514410307 : Int) * 454574339593644899729 ≤ (29152980912289799458 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (29152980912289799458 : Int) * 1099511627776 < ((70514410307 : Int)+1) * 454574339593644899729 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082E0AtanRatio) = N3.frac (70514410307) 1099511627776 := root129_rdn_cert (70514410307 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (70514410307 : Int) * 1099511627776 = (70514410307 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082E0AtanRatio) = q11EdgeS005G016082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082E0AtanUp_exact : rup q11EdgeS005G016082E0AtanRatio = q11EdgeS005G016082E0AtanUp := by
  have hBridge1 : q11EdgeS005G016082E0AtanRatio = N3.frac (29152980912289799458) (454574339593644899729) := by simp only [q11EdgeS005G016082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (454574339593644899729 : Nat) := by decide +kernel
  have hInt3 : ((70514410308 : Int)-1) * 454574339593644899729 < (29152980912289799458 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (29152980912289799458 : Int) * 1099511627776 ≤ (70514410308 : Int) * 454574339593644899729 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082E0AtanRatio) = N3.frac (70514410308) 1099511627776 := root129_rup_cert (70514410308 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082E0AtanUp = N3.frac (17628602577) (274877906944) := by simp only [q11EdgeS005G016082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (70514410308 : Int) * 274877906944 = (17628602577 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082E0AtanRatio) = q11EdgeS005G016082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082E0AtanH0 : Rat := ((812296278902382279850012325314376296559687477106577346977357194545533255932525670478604619159061286385092121909989041039303 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G016082E0AtanH1 : Rat := ((223726788094306032694595110930164209863704960623509548701833520200597361512230896711867761923896113 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G016082E0AtanH2 : Rat := ((110985392748367443934600946412568492749344249625065392721772930357653823383 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G016082E0AtanH3 : Rat := ((13111578493553344338390928178861133858826645608749 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G016082E0AtanH4 : Rat := ((1204857588837493217387245 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G016082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082E0AtanP1 : Rat := ((4972282060943947834249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G016082E0AtanP2 : Rat := ((24723588893584993364515350059663377577394001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G016082E0AtanP3 : Rat := ((122932657537725689782560900312125442463417790922083475625314940249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G016082E0AtanP4 : Rat := ((611255847778999236348163035362727727608992887614060606825557348773381251786586390788001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G016082E0AtanP5 : Rat := ((3039336486558602381330693720624710049614966868364559798430769521580658170115766028880055421095131108446046249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G016082E0AtanP6 : Rat := ((15112438289287744853404844931494340140654648581711115537263147538465266340917591695406506218688001465608030959449345048610440182001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G016082E0AtanH6_exact : hsum (-q11EdgeS005G016082E0AtanDown ^ 2) 6 0 = q11EdgeS005G016082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge8 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (-4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082E0AtanH5_exact : hsum (-q11EdgeS005G016082E0AtanDown ^ 2) 5 1 = q11EdgeS005G016082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge8 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (-4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4972282060943947834249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH6)) = q11EdgeS005G016082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082E0AtanDown ^ 2) 5 0 q11EdgeS005G016082E0AtanH6 q11EdgeS005G016082E0AtanH5 q11EdgeS005G016082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_977ce28d475eaecb : q11EdgeS005G016082E0AtanH4 = N3.frac (1204857588837493217387245) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanH4_exact : hsum (-q11EdgeS005G016082E0AtanDown ^ 2) 4 2 = q11EdgeS005G016082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge8 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (-4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E0AtanH4 = N3.frac (1204857588837493217387245) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_977ce28d475eaecb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4972282060943947834249 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-452025641903995257659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH5) = N3.frac (-452025641903995257659) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-452025641903995257659 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1204857588837493217387245 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH5)) = N3.frac (1204857588837493217387245) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1204857588837493217387245 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1204857588837493217387245 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH5)) = q11EdgeS005G016082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082E0AtanDown ^ 2) 4 1 q11EdgeS005G016082E0AtanH5 q11EdgeS005G016082E0AtanH4 q11EdgeS005G016082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_833ba2091a999461 : q11EdgeS005G016082E0AtanH3 = N3.frac (13111578493553344338390928178861133858826645608749) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanH3_exact : hsum (-q11EdgeS005G016082E0AtanDown ^ 2) 3 3 = q11EdgeS005G016082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge8 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (-4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E0AtanH3 = N3.frac (13111578493553344338390928178861133858826645608749) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_833ba2091a999461
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082E0AtanH4 = N3.frac (1204857588837493217387245) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_977ce28d475eaecb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4972282060943947834249 : Int) * (1204857588837493217387245 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-5990891774968846491747902226487616868106754005 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH4) = N3.frac (-5990891774968846491747902226487616868106754005) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-5990891774968846491747902226487616868106754005 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13111578493553344338390928178861133858826645608749 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH4)) = N3.frac (13111578493553344338390928178861133858826645608749) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13111578493553344338390928178861133858826645608749 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13111578493553344338390928178861133858826645608749 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH4)) = q11EdgeS005G016082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082E0AtanDown ^ 2) 3 2 q11EdgeS005G016082E0AtanH4 q11EdgeS005G016082E0AtanH3 q11EdgeS005G016082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_196336473fc357ba : q11EdgeS005G016082E0AtanH2 = N3.frac (110985392748367443934600946412568492749344249625065392721772930357653823383) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanH2_exact : hsum (-q11EdgeS005G016082E0AtanDown ^ 2) 2 4 = q11EdgeS005G016082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge8 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (-4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E0AtanH2 = N3.frac (110985392748367443934600946412568492749344249625065392721772930357653823383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_196336473fc357ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082E0AtanH3 = N3.frac (13111578493553344338390928178861133858826645608749) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_833ba2091a999461
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4972282060943947834249 : Int) * (13111578493553344338390928178861133858826645608749 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-65194466534153765829359226847074749557447175619720327977652064756244501 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH3) = N3.frac (-65194466534153765829359226847074749557447175619720327977652064756244501) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-65194466534153765829359226847074749557447175619720327977652064756244501 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110985392748367443934600946412568492749344249625065392721772930357653823383 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH3)) = N3.frac (110985392748367443934600946412568492749344249625065392721772930357653823383) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110985392748367443934600946412568492749344249625065392721772930357653823383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110985392748367443934600946412568492749344249625065392721772930357653823383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH3)) = q11EdgeS005G016082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082E0AtanDown ^ 2) 2 3 q11EdgeS005G016082E0AtanH3 q11EdgeS005G016082E0AtanH2 q11EdgeS005G016082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2ee0c344b85a5103 : q11EdgeS005G016082E0AtanH1 = N3.frac (223726788094306032694595110930164209863704960623509548701833520200597361512230896711867761923896113) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanH1_exact : hsum (-q11EdgeS005G016082E0AtanDown ^ 2) 1 5 = q11EdgeS005G016082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge8 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (-4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E0AtanH1 = N3.frac (223726788094306032694595110930164209863704960623509548701833520200597361512230896711867761923896113) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ee0c344b85a5103
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082E0AtanH2 = N3.frac (110985392748367443934600946412568492749344249625065392721772930357653823383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_196336473fc357ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4972282060943947834249 : Int) * (110985392748367443934600946412568492749344249625065392721772930357653823383 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-551850677389525956882168217638762169579014223938992142605848620735709694736361040543257204444367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH2) = N3.frac (-551850677389525956882168217638762169579014223938992142605848620735709694736361040543257204444367) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-551850677389525956882168217638762169579014223938992142605848620735709694736361040543257204444367 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223726788094306032694595110930164209863704960623509548701833520200597361512230896711867761923896113 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH2)) = N3.frac (223726788094306032694595110930164209863704960623509548701833520200597361512230896711867761923896113) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223726788094306032694595110930164209863704960623509548701833520200597361512230896711867761923896113 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223726788094306032694595110930164209863704960623509548701833520200597361512230896711867761923896113 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH2)) = q11EdgeS005G016082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082E0AtanDown ^ 2) 1 4 q11EdgeS005G016082E0AtanH2 q11EdgeS005G016082E0AtanH1 q11EdgeS005G016082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_accc0c6e1f1b2c11 : q11EdgeS005G016082E0AtanH0 = N3.frac (812296278902382279850012325314376296559687477106577346977357194545533255932525670478604619159061286385092121909989041039303) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanH0_exact : hsum (-q11EdgeS005G016082E0AtanDown ^ 2) 0 6 = q11EdgeS005G016082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge8 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (-4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E0AtanH0 = N3.frac (812296278902382279850012325314376296559687477106577346977357194545533255932525670478604619159061286385092121909989041039303) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_accc0c6e1f1b2c11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082E0AtanH1 = N3.frac (223726788094306032694595110930164209863704960623509548701833520200597361512230896711867761923896113) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ee0c344b85a5103
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4972282060943947834249 : Int) * (223726788094306032694595110930164209863704960623509548701833520200597361512230896711867761923896113 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1112432694993925891602213866572443854169847634628059564300502764770745002779305829733667124182130517217377261426419374137 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH1) = N3.frac (-1112432694993925891602213866572443854169847634628059564300502764770745002779305829733667124182130517217377261426419374137) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1112432694993925891602213866572443854169847634628059564300502764770745002779305829733667124182130517217377261426419374137 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812296278902382279850012325314376296559687477106577346977357194545533255932525670478604619159061286385092121909989041039303 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH1)) = N3.frac (812296278902382279850012325314376296559687477106577346977357194545533255932525670478604619159061286385092121909989041039303) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812296278902382279850012325314376296559687477106577346977357194545533255932525670478604619159061286385092121909989041039303 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812296278902382279850012325314376296559687477106577346977357194545533255932525670478604619159061286385092121909989041039303 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082E0AtanDown ^ 2)) * q11EdgeS005G016082E0AtanH1)) = q11EdgeS005G016082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082E0AtanDown ^ 2) 0 5 q11EdgeS005G016082E0AtanH1 q11EdgeS005G016082E0AtanH0 q11EdgeS005G016082E0AtanH1_exact hBridge33
theorem q11EdgeS005G016082E0AtanP0_exact : (q11EdgeS005G016082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G016082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8a9266f77c044e73 : q11EdgeS005G016082E0AtanP1 = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanP1_exact : (q11EdgeS005G016082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G016082E0AtanP1 = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a9266f77c044e73
  have hBridge2 : q11EdgeS005G016082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge10 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4972282060943947834249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082E0AtanP0 * (q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4972282060943947834249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4972282060943947834249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082E0AtanP0 * (q11EdgeS005G016082E0AtanDown ^ 2)) = q11EdgeS005G016082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E0AtanDown ^ 2) 0 q11EdgeS005G016082E0AtanP0 q11EdgeS005G016082E0AtanP1 q11EdgeS005G016082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b6e7ecd017e9ea14 : q11EdgeS005G016082E0AtanP2 = N3.frac (24723588893584993364515350059663377577394001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanP2_exact : (q11EdgeS005G016082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G016082E0AtanP2 = N3.frac (24723588893584993364515350059663377577394001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6e7ecd017e9ea14
  have hBridge2 : q11EdgeS005G016082E0AtanP1 = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a9266f77c044e73
  have hBridge3 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge10 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4972282060943947834249 : Int) * (4972282060943947834249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24723588893584993364515350059663377577394001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082E0AtanP1 * (q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (24723588893584993364515350059663377577394001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24723588893584993364515350059663377577394001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24723588893584993364515350059663377577394001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082E0AtanP1 * (q11EdgeS005G016082E0AtanDown ^ 2)) = q11EdgeS005G016082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E0AtanDown ^ 2) 1 q11EdgeS005G016082E0AtanP1 q11EdgeS005G016082E0AtanP2 q11EdgeS005G016082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bf4b1d73d93fabd4 : q11EdgeS005G016082E0AtanP3 = N3.frac (122932657537725689782560900312125442463417790922083475625314940249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanP3_exact : (q11EdgeS005G016082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G016082E0AtanP3 = N3.frac (122932657537725689782560900312125442463417790922083475625314940249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf4b1d73d93fabd4
  have hBridge2 : q11EdgeS005G016082E0AtanP2 = N3.frac (24723588893584993364515350059663377577394001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6e7ecd017e9ea14
  have hBridge3 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge10 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24723588893584993364515350059663377577394001 : Int) * (4972282060943947834249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (122932657537725689782560900312125442463417790922083475625314940249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082E0AtanP2 * (q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (122932657537725689782560900312125442463417790922083475625314940249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122932657537725689782560900312125442463417790922083475625314940249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (122932657537725689782560900312125442463417790922083475625314940249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082E0AtanP2 * (q11EdgeS005G016082E0AtanDown ^ 2)) = q11EdgeS005G016082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E0AtanDown ^ 2) 2 q11EdgeS005G016082E0AtanP2 q11EdgeS005G016082E0AtanP3 q11EdgeS005G016082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_97aeb2edf9669a24 : q11EdgeS005G016082E0AtanP4 = N3.frac (611255847778999236348163035362727727608992887614060606825557348773381251786586390788001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanP4_exact : (q11EdgeS005G016082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G016082E0AtanP4 = N3.frac (611255847778999236348163035362727727608992887614060606825557348773381251786586390788001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97aeb2edf9669a24
  have hBridge2 : q11EdgeS005G016082E0AtanP3 = N3.frac (122932657537725689782560900312125442463417790922083475625314940249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf4b1d73d93fabd4
  have hBridge3 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge10 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122932657537725689782560900312125442463417790922083475625314940249 : Int) * (4972282060943947834249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (611255847778999236348163035362727727608992887614060606825557348773381251786586390788001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082E0AtanP3 * (q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (611255847778999236348163035362727727608992887614060606825557348773381251786586390788001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (611255847778999236348163035362727727608992887614060606825557348773381251786586390788001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (611255847778999236348163035362727727608992887614060606825557348773381251786586390788001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082E0AtanP3 * (q11EdgeS005G016082E0AtanDown ^ 2)) = q11EdgeS005G016082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E0AtanDown ^ 2) 3 q11EdgeS005G016082E0AtanP3 q11EdgeS005G016082E0AtanP4 q11EdgeS005G016082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6b70a7e26072e0c6 : q11EdgeS005G016082E0AtanP5 = N3.frac (3039336486558602381330693720624710049614966868364559798430769521580658170115766028880055421095131108446046249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanP5_exact : (q11EdgeS005G016082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G016082E0AtanP5 = N3.frac (3039336486558602381330693720624710049614966868364559798430769521580658170115766028880055421095131108446046249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b70a7e26072e0c6
  have hBridge2 : q11EdgeS005G016082E0AtanP4 = N3.frac (611255847778999236348163035362727727608992887614060606825557348773381251786586390788001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97aeb2edf9669a24
  have hBridge3 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge10 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (611255847778999236348163035362727727608992887614060606825557348773381251786586390788001 : Int) * (4972282060943947834249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3039336486558602381330693720624710049614966868364559798430769521580658170115766028880055421095131108446046249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082E0AtanP4 * (q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (3039336486558602381330693720624710049614966868364559798430769521580658170115766028880055421095131108446046249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3039336486558602381330693720624710049614966868364559798430769521580658170115766028880055421095131108446046249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3039336486558602381330693720624710049614966868364559798430769521580658170115766028880055421095131108446046249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082E0AtanP4 * (q11EdgeS005G016082E0AtanDown ^ 2)) = q11EdgeS005G016082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E0AtanDown ^ 2) 4 q11EdgeS005G016082E0AtanP4 q11EdgeS005G016082E0AtanP5 q11EdgeS005G016082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5f1c8b902c0920ac : q11EdgeS005G016082E0AtanP6 = N3.frac (15112438289287744853404844931494340140654648581711115537263147538465266340917591695406506218688001465608030959449345048610440182001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanP6_exact : (q11EdgeS005G016082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G016082E0AtanP6 = N3.frac (15112438289287744853404844931494340140654648581711115537263147538465266340917591695406506218688001465608030959449345048610440182001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f1c8b902c0920ac
  have hBridge2 : q11EdgeS005G016082E0AtanP5 = N3.frac (3039336486558602381330693720624710049614966868364559798430769521580658170115766028880055421095131108446046249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b70a7e26072e0c6
  have hBridge3 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70514410307 : Int) * (70514410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4972282060943947834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E0AtanDown ^ 2) = (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanDown) := pow_two q11EdgeS005G016082E0AtanDown
  have hBridge10 : (q11EdgeS005G016082E0AtanDown ^ 2) = N3.frac (4972282060943947834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3039336486558602381330693720624710049614966868364559798430769521580658170115766028880055421095131108446046249 : Int) * (4972282060943947834249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15112438289287744853404844931494340140654648581711115537263147538465266340917591695406506218688001465608030959449345048610440182001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082E0AtanP5 * (q11EdgeS005G016082E0AtanDown ^ 2)) = N3.frac (15112438289287744853404844931494340140654648581711115537263147538465266340917591695406506218688001465608030959449345048610440182001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15112438289287744853404844931494340140654648581711115537263147538465266340917591695406506218688001465608030959449345048610440182001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15112438289287744853404844931494340140654648581711115537263147538465266340917591695406506218688001465608030959449345048610440182001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082E0AtanP5 * (q11EdgeS005G016082E0AtanDown ^ 2)) = q11EdgeS005G016082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E0AtanDown ^ 2) 5 q11EdgeS005G016082E0AtanP5 q11EdgeS005G016082E0AtanP6 q11EdgeS005G016082E0AtanP5_exact hBridge19
def q11EdgeS005G016082E0AtanSeries : QI := ⟨((900192411448834825867024973064363744791218986494797684611861153862220005461051297918116889489493854743971684199371017102984941940988845578432424208533960477343 : Rat) / (4095 * 2 ^ 520)), ((900192411461619057536713751385389514668806935610598809601522667659115049682207210487203003548636829275809080826338643518215016712842895324165804160773497861473 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G016082E0AtanShifted : QI := ⟨((707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383 : Rat) / (390529632568359375 * 2 ^ 520)), ((141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS005G016082E0AtanPositive : QI := ⟨((707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383 : Rat) / (390529632568359375 * 2 ^ 520)), ((141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS005G016082E0AtanValue : QI := ⟨((580203910791 : Rat) / 1099511627776), ((580203910793 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b9f88ea3eac008cf : q11EdgeS005G016082E0AtanSeries.lo = N3.frac (900192411448834825867024973064363744791218986494797684611861153862220005461051297918116889489493854743971684199371017102984941940988845578432424208533960477343) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9be80fdcd9c524b0 : q11EdgeS005G016082E0AtanSeries.hi = N3.frac (900192411461619057536713751385389514668806935610598809601522667659115049682207210487203003548636829275809080826338643518215016712842895324165804160773497861473) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanSeries_exact : atser q11EdgeS005G016082E0AtanRatio = q11EdgeS005G016082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082E0AtanRatio q11EdgeS005G016082E0AtanDown q11EdgeS005G016082E0AtanUp q11EdgeS005G016082E0AtanH0 q11EdgeS005G016082E0AtanP6 q11EdgeS005G016082E0AtanSeries
    q11EdgeS005G016082E0AtanDown_exact q11EdgeS005G016082E0AtanUp_exact q11EdgeS005G016082E0AtanH0_exact q11EdgeS005G016082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082E0AtanDown = N3.frac (70514410307) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082E0AtanUp = N3.frac (17628602577) (274877906944) := by simp only [q11EdgeS005G016082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082E0AtanH0 = N3.frac (812296278902382279850012325314376296559687477106577346977357194545533255932525670478604619159061286385092121909989041039303) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_accc0c6e1f1b2c11
  have hBridge7 : q11EdgeS005G016082E0AtanP6 = N3.frac (15112438289287744853404844931494340140654648581711115537263147538465266340917591695406506218688001465608030959449345048610440182001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f1c8b902c0920ac
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70514410307 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G016082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (70514410307 : Int) * (812296278902382279850012325314376296559687477106577346977357194545533255932525670478604619159061286385092121909989041039303 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (57278593101371891681109867526225092941404915276382864213192871454682154402939757034938603180207520845117618692354231761718873455296021 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanH0) = N3.frac (57278593101371891681109867526225092941404915276382864213192871454682154402939757034938603180207520845117618692354231761718873455296021) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70514410307 : Int) * (15112438289287744853404844931494340140654648581711115537263147538465266340917591695406506218688001465608030959449345048610440182001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1065644674270053203379716801481101207326341981677673217137256333357616855831499603684190146661912806563702044308969995540135439197498270284307 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanP6) = N3.frac (1065644674270053203379716801481101207326341981677673217137256333357616855831499603684190146661912806563702044308969995540135439197498270284307) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1065644674270053203379716801481101207326341981677673217137256333357616855831499603684190146661912806563702044308969995540135439197498270284307 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1065644674270053203379716801481101207326341981677673217137256333357616855831499603684190146661912806563702044308969995540135439197498270284307 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanP6) / (13 : Rat)) = N3.frac (1065644674270053203379716801481101207326341981677673217137256333357616855831499603684190146661912806563702044308969995540135439197498270284307) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((57278593101371891681109867526225092941404915276382864213192871454682154402939757034938603180207520845117618692354231761718873455296021 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1065644674270053203379716801481101207326341981677673217137256333357616855831499603684190146661912806563702044308969995540135439197498270284307 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (900192411448834825867024973064363744791218986494797684611861153862220005461051297918116889489493854743971684199371017102984941940988845578432424208533960477343 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanH0) - ((q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanP6) / (13 : Rat))) = N3.frac (900192411448834825867024973064363744791218986494797684611861153862220005461051297918116889489493854743971684199371017102984941940988845578432424208533960477343) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((57278593101371891681109867526225092941404915276382864213192871454682154402939757034938603180207520845117618692354231761718873455296021 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1065644674270053203379716801481101207326341981677673217137256333357616855831499603684190146661912806563702044308969995540135439197498270284307 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (900192411448835497223169763197881874012803919588558300207309610796346801932541313216736063334244175783764081204439152235272856592086035863759118632444239590753 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanH0) + ((q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanP6) / (13 : Rat))) = N3.frac (900192411448835497223169763197881874012803919588558300207309610796346801932541313216736063334244175783764081204439152235272856592086035863759118632444239590753) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((17628602577 : Int) * 1099511627776 - (70514410307 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G016082E0AtanUp - q11EdgeS005G016082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((900192411448835497223169763197881874012803919588558300207309610796346801932541313216736063334244175783764081204439152235272856592086035863759118632444239590753 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (900192411461619057536713751385389514668806935610598809601522667659115049682207210487203003548636829275809080826338643518215016712842895324165804160773497861473 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanH0) + ((q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G016082E0AtanUp - q11EdgeS005G016082E0AtanDown)) = N3.frac (900192411461619057536713751385389514668806935610598809601522667659115049682207210487203003548636829275809080826338643518215016712842895324165804160773497861473) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G016082E0AtanSeries.lo = N3.frac (900192411448834825867024973064363744791218986494797684611861153862220005461051297918116889489493854743971684199371017102984941940988845578432424208533960477343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9f88ea3eac008cf
  have hBridge52 : q11EdgeS005G016082E0AtanSeries.hi = N3.frac (900192411461619057536713751385389514668806935610598809601522667659115049682207210487203003548636829275809080826338643518215016712842895324165804160773497861473) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9be80fdcd9c524b0
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (900192411448834825867024973064363744791218986494797684611861153862220005461051297918116889489493854743971684199371017102984941940988845578432424208533960477343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (900192411448834825867024973064363744791218986494797684611861153862220005461051297918116889489493854743971684199371017102984941940988845578432424208533960477343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanH0) - ((q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanP6) / (13 : Rat))) = q11EdgeS005G016082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (900192411461619057536713751385389514668806935610598809601522667659115049682207210487203003548636829275809080826338643518215016712842895324165804160773497861473 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (900192411461619057536713751385389514668806935610598809601522667659115049682207210487203003548636829275809080826338643518215016712842895324165804160773497861473 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanH0) + ((q11EdgeS005G016082E0AtanDown * q11EdgeS005G016082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G016082E0AtanUp - q11EdgeS005G016082E0AtanDown)) = q11EdgeS005G016082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9e133cd9f179b35d : q11EdgeS005G016082E0AtanShifted.lo = N3.frac (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3461090098b4254e : q11EdgeS005G016082E0AtanShifted.hi = N3.frac (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanShifted_exact : atanS q11EdgeS005G016082E0AtanReduced = q11EdgeS005G016082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082E0AtanReduced q11EdgeS005G016082E0AtanRatio q11EdgeS005G016082E0AtanIndex q11EdgeS005G016082E0AtanSeries q11EdgeS005G016082E0AtanShifted
    q11EdgeS005G016082E0AtanIndex_exact q11EdgeS005G016082E0AtanRatio_exact q11EdgeS005G016082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082E0AtanSeries.lo = N3.frac (900192411448834825867024973064363744791218986494797684611861153862220005461051297918116889489493854743971684199371017102984941940988845578432424208533960477343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9f88ea3eac008cf
  have hBridge9 : q11EdgeS005G016082E0AtanSeries.hi = N3.frac (900192411461619057536713751385389514668806935610598809601522667659115049682207210487203003548636829275809080826338643518215016712842895324165804160773497861473) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9be80fdcd9c524b0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (900192411448834825867024973064363744791218986494797684611861153862220005461051297918116889489493854743971684199371017102984941940988845578432424208533960477343 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G016082E0AtanSeries.lo) = N3.frac (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (900192411461619057536713751385389514668806935610598809601522667659115049682207210487203003548636829275809080826338643518215016712842895324165804160773497861473 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G016082E0AtanSeries.hi) = N3.frac (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082E0AtanShifted.lo = N3.frac (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e133cd9f179b35d
  have hBridge21 : q11EdgeS005G016082E0AtanShifted.hi = N3.frac (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3461090098b4254e
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G016082E0AtanSeries.lo) = q11EdgeS005G016082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G016082E0AtanSeries.hi) = q11EdgeS005G016082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_556ea2fc96cf9785 : q11EdgeS005G016082E0AtanPositive.lo = N3.frac (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19f50aa63f63d2cf : q11EdgeS005G016082E0AtanPositive.hi = N3.frac (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E0AtanPositive_exact : atanP q11EdgeS005G016082E0AtanMagnitude = q11EdgeS005G016082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082E0AtanMagnitude q11EdgeS005G016082E0AtanReduced q11EdgeS005G016082E0AtanShifted q11EdgeS005G016082E0AtanPositive
    q11EdgeS005G016082E0AtanReduced_exact q11EdgeS005G016082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082E0AtanMagnitude = N3.frac (102576060283644899729) (175999139655000000000) := by simp only [q11EdgeS005G016082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (102576060283644899729 : Int) * 1 ≤ (1 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082E0AtanShifted.lo = N3.frac (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e133cd9f179b35d
  have hBridge10 : q11EdgeS005G016082E0AtanShifted.hi = N3.frac (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3461090098b4254e
  have hBridge11 : q11EdgeS005G016082E0AtanPositive.lo = N3.frac (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_556ea2fc96cf9785
  have hBridge12 : q11EdgeS005G016082E0AtanPositive.hi = N3.frac (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19f50aa63f63d2cf
  have hInt13 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G016082E0AtanShifted.lo = q11EdgeS005G016082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt19 : (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G016082E0AtanShifted.hi = q11EdgeS005G016082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G016082E0AtanValue_exact : atanI q11EdgeS005G016082E0AtanArgument = q11EdgeS005G016082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082E0AtanArgument q11EdgeS005G016082E0AtanMagnitude q11EdgeS005G016082E0AtanPositive q11EdgeS005G016082E0AtanValue
    q11EdgeS005G016082E0AtanMagnitude_exact q11EdgeS005G016082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082E0AtanArgument = N3.frac (102576060283644899729) (175999139655000000000) := by simp only [q11EdgeS005G016082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 175999139655000000000 ≤ (102576060283644899729 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G016082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082E0AtanPositive.lo = N3.frac (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_556ea2fc96cf9785
  have hBridge10 : q11EdgeS005G016082E0AtanPositive.hi = N3.frac (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19f50aa63f63d2cf
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (580203910791 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 206734750186602826430565131509450911987084641350407360108513204566932817743788799254078312648198009749688171713166366930724951776736956827620017982066925920399288804424286208 rfl
  have hInt13 : (707347077155381745110955922408837324132363017049331248421162207466578799250682372214465743062983195803587237100352713309743616752288660679063211929012663052768875129841398383 : Int) * 1099511627776 < ((580203910791 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1133718703746867269339836049341450940845630276504227671184894610668433971883925430970620790159259742603599925437069482147549514778803111627718014065782546079600711195575713791 rfl
  have hBridge14 : (rdn q11EdgeS005G016082E0AtanPositive.lo) = N3.frac (580203910791) 1099511627776 := root129_rdn_cert (580203910791 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((580203910793 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41361029690906986285461370636689521495465084835483250776023013451930354301583334805069800485370197343191060592574739314631027416354475602402886744497306298730143296673284095 rfl
  have hInt17 : (141469415431320188890426666726833977759612659848348920994695787642263255540422940593210693811555029879150032897732094225527254405325059002011456534184127406016121013725505821 : Int) * 1099511627776 ≤ (580203910793 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 226729661095787032868618865533490849071077898735443755482658549595143003623959511239870020076121353127466558837472430501023865894753538088664719665072588101269856703326715904 rfl
  have hBridge18 : (rup q11EdgeS005G016082E0AtanPositive.hi) = N3.frac (580203910793) 1099511627776 := root129_rup_cert (580203910793 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G016082E0AtanValue.lo = N3.frac (580203910791) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G016082E0AtanValue.hi = N3.frac (580203910793) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (580203910791 : Int) * 1099511627776 = (580203910791 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G016082E0AtanPositive.lo) = q11EdgeS005G016082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (580203910793 : Int) * 1099511627776 = (580203910793 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G016082E0AtanPositive.hi) = q11EdgeS005G016082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G016082E0 : EV := ⟨⟨((16322873219 : Rat) / 274877906944), ((16322873229 : Rat) / 274877906944)⟩, ⟨((422047683391 : Rat) / 2199023255552), ((422047683511 : Rat) / 2199023255552)⟩, ⟨((580203910791 : Rat) / 1099511627776), ((580203910793 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G016082E0AtU_exact : edge q11EdgeS005G016082E0U q11EdgeS005G016082Y = q11EdgeS005G016082E0 := by
  refine q11Edge082_exact q11EdgeS005G016082E0U q11EdgeS005G016082Y q11EdgeS005G016082E0LogArgument q11EdgeS005G016082E0AtanArgument q11EdgeS005G016082E0LogValue q11EdgeS005G016082E0AtanValue q11EdgeS005G016082E0
    q11EdgeS005G016082E0LogArgument_exact q11EdgeS005G016082E0AtanArgument_exact q11EdgeS005G016082E0LogValue_exact q11EdgeS005G016082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082E0U = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 168135417552297605000 ≤ (102576060283644899729 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G016082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082E0LogValue.lo = N3.frac (422047683391) (1099511627776) := by simp only [q11EdgeS005G016082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082E0LogValue.hi = N3.frac (422047683511) (1099511627776) := by simp only [q11EdgeS005G016082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (422047683391 : Int) * (2199023255552 : Int) = (422047683391 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.lo) = N3.frac (422047683391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (422047683511 : Int) * (2199023255552 : Int) = (422047683511 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.hi) = N3.frac (422047683511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082E0AtanValue.lo = N3.frac (580203910791) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082E0AtanValue.hi = N3.frac (580203910793) (1099511627776) := by simp only [q11EdgeS005G016082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((422047683391 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1776975572161 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1776975572161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (102576060283644899729 : Int) * (-1776975572161 : Int) * (369733693279448362564672552960000 : Int) = (-182275153412551123646489248844369 : Int) * 168135417552297605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.lo) - (1 : Rat))) = N3.frac (-182275153412551123646489248844369) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (580203910791 : Int) * (577708895749138066507300864 : Int) = (319110591011507407865953125 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082E0AtanValue.lo) = N3.frac (319110591011507407865953125) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-182275153412551123646489248844369 : Int) * 577708895749138066507300864 + (319110591011507407865953125 : Int) * 369733693279448362564672552960000) * (369733693279448362564672552960000 : Int) = (21955624834813617387720751155631 : Int) * 369733693279448362564672552960000 * 577708895749138066507300864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082E0AtanValue.lo)) = N3.frac (21955624834813617387720751155631) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((422047683511 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1776975572041 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1776975572041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (102576060283644899729 : Int) * (-1776975572041 : Int) * (369733693279448362564672552960000 : Int) = (-182275153400241996412451860876889 : Int) * 168135417552297605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.hi) - (1 : Rat))) = N3.frac (-182275153400241996412451860876889) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (580203910793 : Int) * (577708895749138066507300864 : Int) = (319110591012607402488796875 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082E0AtanValue.hi) = N3.frac (319110591012607402488796875) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-182275153400241996412451860876889 : Int) * 577708895749138066507300864 + (319110591012607402488796875 : Int) * 369733693279448362564672552960000) * (369733693279448362564672552960000 : Int) = (21955624847826741180378139123111 : Int) * 369733693279448362564672552960000 * 577708895749138066507300864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082E0AtanValue.hi)) = N3.frac (21955624847826741180378139123111) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (369733693279448362564672552960000 : Nat) := by decide +kernel
  have hInt79 : (65291492876 : Int) * 369733693279448362564672552960000 ≤ (21955624834813617387720751155631 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (21955624834813617387720751155631 : Int) * 1099511627776 < ((65291492876 : Int)+1) * 369733693279448362564672552960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082E0AtanValue.lo))) = N3.frac (65291492876) 1099511627776 := root129_rdn_cert (65291492876 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (369733693279448362564672552960000 : Nat) := by decide +kernel
  have hInt83 : ((65291492916 : Int)-1) * 369733693279448362564672552960000 < (21955624847826741180378139123111 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (21955624847826741180378139123111 : Int) * 1099511627776 ≤ (65291492916 : Int) * 369733693279448362564672552960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082E0AtanValue.hi))) = N3.frac (65291492916) 1099511627776 := root129_rup_cert (65291492916 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082E0.g.lo = N3.frac (16322873219) (274877906944) := by simp only [q11EdgeS005G016082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (65291492876 : Int) * 274877906944 = (16322873219 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082E0AtanValue.lo))) = q11EdgeS005G016082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082E0.g.hi = N3.frac (16322873229) (274877906944) := by simp only [q11EdgeS005G016082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (65291492916 : Int) * 274877906944 = (16322873229 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082E0AtanValue.hi))) = q11EdgeS005G016082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082E0.l.lo = N3.frac (422047683391) (2199023255552) := by simp only [q11EdgeS005G016082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (422047683391 : Int) * 2199023255552 = (422047683391 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.lo) = q11EdgeS005G016082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082E0.l.hi = N3.frac (422047683511) (2199023255552) := by simp only [q11EdgeS005G016082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (422047683511 : Int) * 2199023255552 = (422047683511 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E0LogValue.hi) = q11EdgeS005G016082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082E0.a.lo = N3.frac (580203910791) (1099511627776) := by simp only [q11EdgeS005G016082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (580203910791 : Int) * 1099511627776 = (580203910791 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082E0AtanValue.lo = q11EdgeS005G016082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082E0.a.hi = N3.frac (580203910793) (1099511627776) := by simp only [q11EdgeS005G016082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (580203910793 : Int) * 1099511627776 = (580203910793 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082E0AtanValue.hi = q11EdgeS005G016082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082E0_exact : edge (q11EdgeS005G016082X) q11EdgeS005G016082Y = q11EdgeS005G016082E0 := by
  rw [q11EdgeS005G016082E0U_exact]
  exact q11EdgeS005G016082E0AtU_exact

end Li2Lean.P0.Q11Data
end
