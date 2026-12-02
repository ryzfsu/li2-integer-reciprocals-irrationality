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

def q11EdgeS005G016082E2U : Rat := ((-233694774820950310271 : Rat) / 168135417552297605000)
def q11EdgeS005G016082E2LogArgument : Rat := ((85588944937914864641006859442051168093441 : Rat) / 28269518635485465554585214488736025000000)
def q11EdgeS005G016082E2AtanArgument : Rat := ((-233694774820950310271 : Rat) / 175999139655000000000)
theorem q11EdgeS005G016082E2U_exact : q11EdgeS005G016082X - 2 = q11EdgeS005G016082E2U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 1 - (2 : Int) * 168135417552297605000) * (168135417552297605000 : Int) = (-233694774820950310271 : Int) * 168135417552297605000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X - (2 : Rat)) = N3.frac (-233694774820950310271) (168135417552297605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082E2U = N3.frac (-233694774820950310271) (168135417552297605000) := by simp only [q11EdgeS005G016082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-233694774820950310271 : Int) * 168135417552297605000 = (-233694774820950310271 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X - (2 : Rat)) = q11EdgeS005G016082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082E2LogArgument_exact : q11EdgeS005G016082E2U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082E2LogArgument := by
  have hBridge1 : q11EdgeS005G016082E2U = N3.frac (-233694774820950310271) (168135417552297605000) := by simp only [q11EdgeS005G016082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-233694774820950310271 : Int) * (-233694774820950310271 : Int) * (28269518635485465554585214488736025000000 : Int) = (54613247778614671121981859442051168093441 : Int) * 168135417552297605000 * 168135417552297605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E2U * q11EdgeS005G016082E2U) = N3.frac (54613247778614671121981859442051168093441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2U ^ 2) = (q11EdgeS005G016082E2U * q11EdgeS005G016082E2U) := pow_two q11EdgeS005G016082E2U
  have hBridge8 : (q11EdgeS005G016082E2U ^ 2) = N3.frac (54613247778614671121981859442051168093441) (28269518635485465554585214488736025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54613247778614671121981859442051168093441 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 28269518635485465554585214488736025000000) * (28269518635485465554585214488736025000000 : Int) = (85588944937914864641006859442051168093441 : Int) * 28269518635485465554585214488736025000000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082E2U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (85588944937914864641006859442051168093441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082E2LogArgument = N3.frac (85588944937914864641006859442051168093441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (85588944937914864641006859442051168093441 : Int) * 28269518635485465554585214488736025000000 = (85588944937914864641006859442051168093441 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082E2U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082E2AtanArgument_exact : q11EdgeS005G016082E2U / q11EdgeS005G016082Y = q11EdgeS005G016082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G016082E2U = N3.frac (-233694774820950310271) (168135417552297605000) := by simp only [q11EdgeS005G016082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-233694774820950310271 : Int) * 33627083510459521 * (175999139655000000000 : Int) = (-233694774820950310271 : Int) * 168135417552297605000 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E2U / q11EdgeS005G016082Y) = N3.frac (-233694774820950310271) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082E2AtanArgument = N3.frac (-233694774820950310271) (175999139655000000000) := by simp only [q11EdgeS005G016082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-233694774820950310271 : Int) * 175999139655000000000 = (-233694774820950310271 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082E2U / q11EdgeS005G016082Y) = q11EdgeS005G016082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082E2LogK : Int := 2
def q11EdgeS005G016082E2LogDown : Rat := ((208055453167 : Rat) / 274877906944)
def q11EdgeS005G016082E2LogUp : Rat := ((832221812669 : Rat) / 1099511627776)
def q11EdgeS005G016082E2LogY : Rat := ((-66822453777 : Rat) / 482933360111)
theorem q11EdgeS005G016082E2LogK_exact : logRed q11EdgeS005G016082E2LogArgument = q11EdgeS005G016082E2LogK := by
  have hBridge1 : q11EdgeS005G016082E2LogArgument = N3.frac (85588944937914864641006859442051168093441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28269518635485465554585214488736025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (7994235751774675355826548805343220916161 : Int) * 85588944937914864641006859442051168093441 + (-24203390669711812735567177662202046623987 : Int) * 28269518635485465554585214488736025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082E2LogArgument.num = (85588944937914864641006859442051168093441 : Int) ∧ q11EdgeS005G016082E2LogArgument.den = (28269518635485465554585214488736025000000 : Nat) := N3.canonical hInt2 (7994235751774675355826548805343220916161) (-24203390669711812735567177662202046623987) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 85588944937914864641006859442051168093441 := by decide +kernel
  have hInt6 : (85588944937914864641006859442051168093441 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 85588944937914864641006859442051168093441 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28269518635485465554585214488736025000000 := by decide +kernel
  have hInt9 : (28269518635485465554585214488736025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28269518635485465554585214488736025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (56539037270970931109170428977472050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (85588944937914864641006859442051168093441 : Int) * 1 * (56539037270970931109170428977472050000000 : Int) = (85588944937914864641006859442051168093441 : Int) * 28269518635485465554585214488736025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082E2LogArgument / pow2z (1 : Int)) = N3.frac (85588944937914864641006859442051168093441) (56539037270970931109170428977472050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (56539037270970931109170428977472050000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 56539037270970931109170428977472050000000 < (85588944937914864641006859442051168093441 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G016082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (135 : Int) - 134 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 85588944937914864641006859442051168093441 : Int) - (Nat.log2 28269518635485465554585214488736025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G016082E2LogArgument (1) he hBridge42
theorem q11EdgeS005G016082E2LogDown_exact : rdn (q11EdgeS005G016082E2LogArgument / pow2z q11EdgeS005G016082E2LogK) = q11EdgeS005G016082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G016082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G016082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E2LogArgument = N3.frac (85588944937914864641006859442051168093441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (113078074541941862218340857954944100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (85588944937914864641006859442051168093441 : Int) * 1 * (113078074541941862218340857954944100000000 : Int) = (85588944937914864641006859442051168093441 : Int) * 28269518635485465554585214488736025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E2LogArgument / pow2z q11EdgeS005G016082E2LogK) = N3.frac (85588944937914864641006859442051168093441) (113078074541941862218340857954944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (113078074541941862218340857954944100000000 : Nat) := by decide +kernel
  have hInt17 : (832221812668 : Int) * 113078074541941862218340857954944100000000 ≤ (85588944937914864641006859442051168093441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (85588944937914864641006859442051168093441 : Int) * 1099511627776 < ((832221812668 : Int)+1) * 113078074541941862218340857954944100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082E2LogArgument / pow2z q11EdgeS005G016082E2LogK)) = N3.frac (832221812668) 1099511627776 := root129_rdn_cert (832221812668 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082E2LogDown = N3.frac (208055453167) (274877906944) := by simp only [q11EdgeS005G016082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (832221812668 : Int) * 274877906944 = (208055453167 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082E2LogArgument / pow2z q11EdgeS005G016082E2LogK)) = q11EdgeS005G016082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082E2LogUp_exact : rup (q11EdgeS005G016082E2LogArgument / pow2z q11EdgeS005G016082E2LogK) = q11EdgeS005G016082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G016082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G016082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E2LogArgument = N3.frac (85588944937914864641006859442051168093441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (113078074541941862218340857954944100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (85588944937914864641006859442051168093441 : Int) * 1 * (113078074541941862218340857954944100000000 : Int) = (85588944937914864641006859442051168093441 : Int) * 28269518635485465554585214488736025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E2LogArgument / pow2z q11EdgeS005G016082E2LogK) = N3.frac (85588944937914864641006859442051168093441) (113078074541941862218340857954944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (113078074541941862218340857954944100000000 : Nat) := by decide +kernel
  have hInt17 : ((832221812669 : Int)-1) * 113078074541941862218340857954944100000000 < (85588944937914864641006859442051168093441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (85588944937914864641006859442051168093441 : Int) * 1099511627776 ≤ (832221812669 : Int) * 113078074541941862218340857954944100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082E2LogArgument / pow2z q11EdgeS005G016082E2LogK)) = N3.frac (832221812669) 1099511627776 := root129_rup_cert (832221812669 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082E2LogUp = N3.frac (832221812669) (1099511627776) := by simp only [q11EdgeS005G016082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (832221812669 : Int) * 1099511627776 = (832221812669 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082E2LogArgument / pow2z q11EdgeS005G016082E2LogK)) = q11EdgeS005G016082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082E2LogY_exact : logCoordinate q11EdgeS005G016082E2LogDown = q11EdgeS005G016082E2LogY := by
  have hBridge1 : q11EdgeS005G016082E2LogDown = N3.frac (208055453167) (274877906944) := by simp only [q11EdgeS005G016082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((208055453167 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-66822453777 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082E2LogDown - (1 : Rat)) = N3.frac (-66822453777) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((208055453167 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (482933360111 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082E2LogDown + (1 : Rat)) = N3.frac (482933360111) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-66822453777 : Int) * 274877906944 * (482933360111 : Int) = (-66822453777 : Int) * 274877906944 * (482933360111 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082E2LogDown - (1 : Rat)) / (q11EdgeS005G016082E2LogDown + (1 : Rat))) = N3.frac (-66822453777) (482933360111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082E2LogDown = ((q11EdgeS005G016082E2LogDown - (1 : Rat)) / (q11EdgeS005G016082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082E2LogDown = N3.frac (-66822453777) (482933360111) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-66822453777 : Int) * 482933360111 = (-66822453777 : Int) * 482933360111 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082E2LogDown = q11EdgeS005G016082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082E2LogH0 : Rat := ((267379239088723893585356464186765449514145315524583056341089370511731591813732519100013849238835554731144256493891454092 : Rat) / 265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385)
def q11EdgeS005G016082E2LogH1 : Rat := ((1152357744638304931515587716815874254029858748242222762300063011491688919588817623830376184015649 : Rat) / 3417272703739596832010996193658395639056942999702322556471226668770881325805342992625352452311555)
def q11EdgeS005G016082E2LogH2 : Rat := ((990379196857213520046859282937964640496595921253346807172646082388863072 : Rat) / 4884093501367068878261242271233027340648615363230201229959969349144181985)
def q11EdgeS005G016082E2LogH3 : Rat := ((607380368595160732115223303967710429259579258615 : Rat) / 4188317070040972563114485230442640987164498422157)
def q11EdgeS005G016082E2LogH4 : Rat := ((2605658096348122579347092 : Rat) / 23089238400501979787299779)
def q11EdgeS005G016082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082E2LogP1 : Rat := ((4465240328779301565729 : Rat) / 233224630308100805932321)
def q11EdgeS005G016082E2LogP2 : Rat := ((19938371193757085142540657968571670907301441 : Rat) / 54393728182350293027460847148605727106032447041)
def q11EdgeS005G016082E2LogP3 : Rat := ((89029619144535642303583061622589879393576507617526378989477915489 : Rat) / 12685957146407971112366863042163707378308091852545977220675245062712161)
def q11EdgeS005G016082E2LogP4 : Rat := ((397538645860042332442935085256726413542141790254621432479118678535318628748844840676481 : Rat) / 2958677665575408512563633068102507046802548051690322559715347765169594221476487439502469655681)
def q11EdgeS005G016082E2LogP5 : Rat := ((1775105593742573755767893934845453460496051847341434854748439337203110753699585397813233818965033190845919649 : Rat) / 690036504754659360699245144535610409911758141737131556729233281310937936054067521708546192376708569517770935059165601)
def q11EdgeS005G016082E2LogP6 : Rat := ((7926273085021067353307116518334707027387990186929448952463496691903833330371423125243058840350115873459945350891082924456626109121 : Rat) / 160933508720499473412750390795205821426061976114907559993354035699113586195220493213884347997589019901393672895596922540661990241705137289921)
theorem q11EdgeS005G016082E2LogH6_exact : hsum (q11EdgeS005G016082E2LogY ^ 2) 6 0 = q11EdgeS005G016082E2LogH6 := by
  have hBridge1 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge8 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082E2LogH5_exact : hsum (q11EdgeS005G016082E2LogY ^ 2) 5 1 = q11EdgeS005G016082E2LogH5 := by
  have hBridge1 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge8 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4465240328779301565729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 233224630308100805932321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH6)) = q11EdgeS005G016082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082E2LogY ^ 2) 5 0 q11EdgeS005G016082E2LogH6 q11EdgeS005G016082E2LogH5 q11EdgeS005G016082E2LogH6_exact hBridge32
theorem q11EdgeS005G016082E2LogH4_exact : hsum (q11EdgeS005G016082E2LogY ^ 2) 4 2 = q11EdgeS005G016082E2LogH4 := by
  have hBridge1 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge8 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E2LogH4 = N3.frac (2605658096348122579347092) (23089238400501979787299779) := by simp only [q11EdgeS005G016082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2565470933389108865255531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4465240328779301565729 : Int) * (1 : Int) * (2565470933389108865255531 : Int) = (4465240328779301565729 : Int) * 233224630308100805932321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH5) = N3.frac (4465240328779301565729) (2565470933389108865255531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2565470933389108865255531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23089238400501979787299779 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2565470933389108865255531 + (4465240328779301565729 : Int) * 9) * (23089238400501979787299779 : Int) = (2605658096348122579347092 : Int) * 9 * 2565470933389108865255531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH5)) = N3.frac (2605658096348122579347092) (23089238400501979787299779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23089238400501979787299779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23089238400501979787299779 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2605658096348122579347092 : Int) * 23089238400501979787299779 = (2605658096348122579347092 : Int) * 23089238400501979787299779 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH5)) = q11EdgeS005G016082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082E2LogY ^ 2) 4 1 q11EdgeS005G016082E2LogH5 q11EdgeS005G016082E2LogH4 q11EdgeS005G016082E2LogH5_exact hBridge32
theorem q11EdgeS005G016082E2LogH3_exact : hsum (q11EdgeS005G016082E2LogY ^ 2) 3 3 = q11EdgeS005G016082E2LogH3 := by
  have hBridge1 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge8 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E2LogH3 = N3.frac (607380368595160732115223303967710429259579258615) (4188317070040972563114485230442640987164498422157) := by simp only [q11EdgeS005G016082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082E2LogH4 = N3.frac (2605658096348122579347092) (23089238400501979787299779) := by simp only [q11EdgeS005G016082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23089238400501979787299779 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (598331010005853223302069318634662998166356917451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4465240328779301565729 : Int) * (2605658096348122579347092 : Int) * (598331010005853223302069318634662998166356917451 : Int) = (1292765512758215544736283619006775870460334452 : Int) * 233224630308100805932321 * 23089238400501979787299779 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH4) = N3.frac (1292765512758215544736283619006775870460334452) (598331010005853223302069318634662998166356917451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (598331010005853223302069318634662998166356917451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4188317070040972563114485230442640987164498422157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 598331010005853223302069318634662998166356917451 + (1292765512758215544736283619006775870460334452 : Int) * 7) * (4188317070040972563114485230442640987164498422157 : Int) = (607380368595160732115223303967710429259579258615 : Int) * 7 * 598331010005853223302069318634662998166356917451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH4)) = N3.frac (607380368595160732115223303967710429259579258615) (4188317070040972563114485230442640987164498422157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4188317070040972563114485230442640987164498422157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4188317070040972563114485230442640987164498422157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (607380368595160732115223303967710429259579258615 : Int) * 4188317070040972563114485230442640987164498422157 = (607380368595160732115223303967710429259579258615 : Int) * 4188317070040972563114485230442640987164498422157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH4)) = q11EdgeS005G016082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082E2LogY ^ 2) 3 2 q11EdgeS005G016082E2LogH4 q11EdgeS005G016082E2LogH3 q11EdgeS005G016082E2LogH4_exact hBridge32
theorem q11EdgeS005G016082E2LogH2_exact : hsum (q11EdgeS005G016082E2LogY ^ 2) 2 4 = q11EdgeS005G016082E2LogH2 := by
  have hBridge1 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge8 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E2LogH2 = N3.frac (990379196857213520046859282937964640496595921253346807172646082388863072) (4884093501367068878261242271233027340648615363230201229959969349144181985) := by simp only [q11EdgeS005G016082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082E2LogH3 = N3.frac (607380368595160732115223303967710429259579258615) (4188317070040972563114485230442640987164498422157) := by simp only [q11EdgeS005G016082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4188317070040972563114485230442640987164498422157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (976818700273413775652248454246605468129723072646040245991993869828836397 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4465240328779301565729 : Int) * (607380368595160732115223303967710429259579258615 : Int) * (976818700273413775652248454246605468129723072646040245991993869828836397 : Int) = (2712099316759948878922165738271834473374569721461312236130442512005335 : Int) * 233224630308100805932321 * 4188317070040972563114485230442640987164498422157 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH3) = N3.frac (2712099316759948878922165738271834473374569721461312236130442512005335) (976818700273413775652248454246605468129723072646040245991993869828836397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (976818700273413775652248454246605468129723072646040245991993869828836397 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4884093501367068878261242271233027340648615363230201229959969349144181985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 976818700273413775652248454246605468129723072646040245991993869828836397 + (2712099316759948878922165738271834473374569721461312236130442512005335 : Int) * 5) * (4884093501367068878261242271233027340648615363230201229959969349144181985 : Int) = (990379196857213520046859282937964640496595921253346807172646082388863072 : Int) * 5 * 976818700273413775652248454246605468129723072646040245991993869828836397 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH3)) = N3.frac (990379196857213520046859282937964640496595921253346807172646082388863072) (4884093501367068878261242271233027340648615363230201229959969349144181985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4884093501367068878261242271233027340648615363230201229959969349144181985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4884093501367068878261242271233027340648615363230201229959969349144181985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (990379196857213520046859282937964640496595921253346807172646082388863072 : Int) * 4884093501367068878261242271233027340648615363230201229959969349144181985 = (990379196857213520046859282937964640496595921253346807172646082388863072 : Int) * 4884093501367068878261242271233027340648615363230201229959969349144181985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH3)) = q11EdgeS005G016082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082E2LogY ^ 2) 2 3 q11EdgeS005G016082E2LogH3 q11EdgeS005G016082E2LogH2 q11EdgeS005G016082E2LogH3_exact hBridge32
theorem q11EdgeS005G016082E2LogH1_exact : hsum (q11EdgeS005G016082E2LogY ^ 2) 1 5 = q11EdgeS005G016082E2LogH1 := by
  have hBridge1 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge8 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E2LogH1 = N3.frac (1152357744638304931515587716815874254029858748242222762300063011491688919588817623830376184015649) (3417272703739596832010996193658395639056942999702322556471226668770881325805342992625352452311555) := by simp only [q11EdgeS005G016082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082E2LogH2 = N3.frac (990379196857213520046859282937964640496595921253346807172646082388863072) (4884093501367068878261242271233027340648615363230201229959969349144181985) := by simp only [q11EdgeS005G016082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4884093501367068878261242271233027340648615363230201229959969349144181985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1139090901246532277336998731219465213018980999900774185490408889590293775268447664208450817437185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4465240328779301565729 : Int) * (990379196857213520046859282937964640496595921253346807172646082388863072 : Int) * (1139090901246532277336998731219465213018980999900774185490408889590293775268447664208450817437185 : Int) = (4422281130590884726196328532136347003625916113816192269884707300465048106789986540641788859488 : Int) * 233224630308100805932321 * 4884093501367068878261242271233027340648615363230201229959969349144181985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH2) = N3.frac (4422281130590884726196328532136347003625916113816192269884707300465048106789986540641788859488) (1139090901246532277336998731219465213018980999900774185490408889590293775268447664208450817437185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1139090901246532277336998731219465213018980999900774185490408889590293775268447664208450817437185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3417272703739596832010996193658395639056942999702322556471226668770881325805342992625352452311555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1139090901246532277336998731219465213018980999900774185490408889590293775268447664208450817437185 + (4422281130590884726196328532136347003625916113816192269884707300465048106789986540641788859488 : Int) * 3) * (3417272703739596832010996193658395639056942999702322556471226668770881325805342992625352452311555 : Int) = (1152357744638304931515587716815874254029858748242222762300063011491688919588817623830376184015649 : Int) * 3 * 1139090901246532277336998731219465213018980999900774185490408889590293775268447664208450817437185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH2)) = N3.frac (1152357744638304931515587716815874254029858748242222762300063011491688919588817623830376184015649) (3417272703739596832010996193658395639056942999702322556471226668770881325805342992625352452311555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3417272703739596832010996193658395639056942999702322556471226668770881325805342992625352452311555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3417272703739596832010996193658395639056942999702322556471226668770881325805342992625352452311555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1152357744638304931515587716815874254029858748242222762300063011491688919588817623830376184015649 : Int) * 3417272703739596832010996193658395639056942999702322556471226668770881325805342992625352452311555 = (1152357744638304931515587716815874254029858748242222762300063011491688919588817623830376184015649 : Int) * 3417272703739596832010996193658395639056942999702322556471226668770881325805342992625352452311555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH2)) = q11EdgeS005G016082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082E2LogY ^ 2) 1 4 q11EdgeS005G016082E2LogH2 q11EdgeS005G016082E2LogH1 q11EdgeS005G016082E2LogH2_exact hBridge32
theorem q11EdgeS005G016082E2LogH0_exact : hsum (q11EdgeS005G016082E2LogY ^ 2) 0 6 = q11EdgeS005G016082E2LogH0 := by
  have hBridge1 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge8 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082E2LogH0 = N3.frac (267379239088723893585356464186765449514145315524583056341089370511731591813732519100013849238835554731144256493891454092) (265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385) := by simp only [q11EdgeS005G016082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082E2LogH1 = N3.frac (1152357744638304931515587716815874254029858748242222762300063011491688919588817623830376184015649) (3417272703739596832010996193658395639056942999702322556471226668770881325805342992625352452311555) := by simp only [q11EdgeS005G016082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3417272703739596832010996193658395639056942999702322556471226668770881325805342992625352452311555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4465240328779301565729 : Int) * (1152357744638304931515587716815874254029858748242222762300063011491688919588817623830376184015649 : Int) * (265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 : Int) = (1715184758180039716147083540555441698118430955787407000334557207020486432916523242223565173802755466802446496112697707 : Int) * 233224630308100805932321 * 3417272703739596832010996193658395639056942999702322556471226668770881325805342992625352452311555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH1) = N3.frac (1715184758180039716147083540555441698118430955787407000334557207020486432916523242223565173802755466802446496112697707) (265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 + (1715184758180039716147083540555441698118430955787407000334557207020486432916523242223565173802755466802446496112697707 : Int) * 1) * (265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 : Int) = (267379239088723893585356464186765449514145315524583056341089370511731591813732519100013849238835554731144256493891454092 : Int) * 1 * 265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH1)) = N3.frac (267379239088723893585356464186765449514145315524583056341089370511731591813732519100013849238835554731144256493891454092) (265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (267379239088723893585356464186765449514145315524583056341089370511731591813732519100013849238835554731144256493891454092 : Int) * 265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 = (267379239088723893585356464186765449514145315524583056341089370511731591813732519100013849238835554731144256493891454092 : Int) * 265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082E2LogY ^ 2) * q11EdgeS005G016082E2LogH1)) = q11EdgeS005G016082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082E2LogY ^ 2) 0 5 q11EdgeS005G016082E2LogH1 q11EdgeS005G016082E2LogH0 q11EdgeS005G016082E2LogH1_exact hBridge32
theorem q11EdgeS005G016082E2LogP0_exact : (q11EdgeS005G016082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082E2LogP0 := by
  have hBridge1 : q11EdgeS005G016082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082E2LogP1_exact : (q11EdgeS005G016082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082E2LogP1 := by
  have hBridge1 : q11EdgeS005G016082E2LogP1 = N3.frac (4465240328779301565729) (233224630308100805932321) := by simp only [q11EdgeS005G016082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge10 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4465240328779301565729 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 1 * 233224630308100805932321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E2LogP0 * (q11EdgeS005G016082E2LogY ^ 2)) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4465240328779301565729 : Int) * 233224630308100805932321 = (4465240328779301565729 : Int) * 233224630308100805932321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082E2LogP0 * (q11EdgeS005G016082E2LogY ^ 2)) = q11EdgeS005G016082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E2LogY ^ 2) 0 q11EdgeS005G016082E2LogP0 q11EdgeS005G016082E2LogP1 q11EdgeS005G016082E2LogP0_exact hBridge19
theorem q11EdgeS005G016082E2LogP2_exact : (q11EdgeS005G016082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082E2LogP2 := by
  have hBridge1 : q11EdgeS005G016082E2LogP2 = N3.frac (19938371193757085142540657968571670907301441) (54393728182350293027460847148605727106032447041) := by simp only [q11EdgeS005G016082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E2LogP1 = N3.frac (4465240328779301565729) (233224630308100805932321) := by simp only [q11EdgeS005G016082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge10 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge9.trans hBridge8
  have hInt11 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (54393728182350293027460847148605727106032447041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4465240328779301565729 : Int) * (4465240328779301565729 : Int) * (54393728182350293027460847148605727106032447041 : Int) = (19938371193757085142540657968571670907301441 : Int) * 233224630308100805932321 * 233224630308100805932321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E2LogP1 * (q11EdgeS005G016082E2LogY ^ 2)) = N3.frac (19938371193757085142540657968571670907301441) (54393728182350293027460847148605727106032447041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54393728182350293027460847148605727106032447041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (54393728182350293027460847148605727106032447041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19938371193757085142540657968571670907301441 : Int) * 54393728182350293027460847148605727106032447041 = (19938371193757085142540657968571670907301441 : Int) * 54393728182350293027460847148605727106032447041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082E2LogP1 * (q11EdgeS005G016082E2LogY ^ 2)) = q11EdgeS005G016082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E2LogY ^ 2) 1 q11EdgeS005G016082E2LogP1 q11EdgeS005G016082E2LogP2 q11EdgeS005G016082E2LogP1_exact hBridge19
theorem q11EdgeS005G016082E2LogP3_exact : (q11EdgeS005G016082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082E2LogP3 := by
  have hBridge1 : q11EdgeS005G016082E2LogP3 = N3.frac (89029619144535642303583061622589879393576507617526378989477915489) (12685957146407971112366863042163707378308091852545977220675245062712161) := by simp only [q11EdgeS005G016082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E2LogP2 = N3.frac (19938371193757085142540657968571670907301441) (54393728182350293027460847148605727106032447041) := by simp only [q11EdgeS005G016082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge10 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge9.trans hBridge8
  have hInt11 : (54393728182350293027460847148605727106032447041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12685957146407971112366863042163707378308091852545977220675245062712161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19938371193757085142540657968571670907301441 : Int) * (4465240328779301565729 : Int) * (12685957146407971112366863042163707378308091852545977220675245062712161 : Int) = (89029619144535642303583061622589879393576507617526378989477915489 : Int) * 54393728182350293027460847148605727106032447041 * 233224630308100805932321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E2LogP2 * (q11EdgeS005G016082E2LogY ^ 2)) = N3.frac (89029619144535642303583061622589879393576507617526378989477915489) (12685957146407971112366863042163707378308091852545977220675245062712161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12685957146407971112366863042163707378308091852545977220675245062712161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12685957146407971112366863042163707378308091852545977220675245062712161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (89029619144535642303583061622589879393576507617526378989477915489 : Int) * 12685957146407971112366863042163707378308091852545977220675245062712161 = (89029619144535642303583061622589879393576507617526378989477915489 : Int) * 12685957146407971112366863042163707378308091852545977220675245062712161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082E2LogP2 * (q11EdgeS005G016082E2LogY ^ 2)) = q11EdgeS005G016082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E2LogY ^ 2) 2 q11EdgeS005G016082E2LogP2 q11EdgeS005G016082E2LogP3 q11EdgeS005G016082E2LogP2_exact hBridge19
theorem q11EdgeS005G016082E2LogP4_exact : (q11EdgeS005G016082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082E2LogP4 := by
  have hBridge1 : q11EdgeS005G016082E2LogP4 = N3.frac (397538645860042332442935085256726413542141790254621432479118678535318628748844840676481) (2958677665575408512563633068102507046802548051690322559715347765169594221476487439502469655681) := by simp only [q11EdgeS005G016082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E2LogP3 = N3.frac (89029619144535642303583061622589879393576507617526378989477915489) (12685957146407971112366863042163707378308091852545977220675245062712161) := by simp only [q11EdgeS005G016082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge10 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge9.trans hBridge8
  have hInt11 : (12685957146407971112366863042163707378308091852545977220675245062712161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2958677665575408512563633068102507046802548051690322559715347765169594221476487439502469655681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (89029619144535642303583061622589879393576507617526378989477915489 : Int) * (4465240328779301565729 : Int) * (2958677665575408512563633068102507046802548051690322559715347765169594221476487439502469655681 : Int) = (397538645860042332442935085256726413542141790254621432479118678535318628748844840676481 : Int) * 12685957146407971112366863042163707378308091852545977220675245062712161 * 233224630308100805932321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E2LogP3 * (q11EdgeS005G016082E2LogY ^ 2)) = N3.frac (397538645860042332442935085256726413542141790254621432479118678535318628748844840676481) (2958677665575408512563633068102507046802548051690322559715347765169594221476487439502469655681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2958677665575408512563633068102507046802548051690322559715347765169594221476487439502469655681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2958677665575408512563633068102507046802548051690322559715347765169594221476487439502469655681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (397538645860042332442935085256726413542141790254621432479118678535318628748844840676481 : Int) * 2958677665575408512563633068102507046802548051690322559715347765169594221476487439502469655681 = (397538645860042332442935085256726413542141790254621432479118678535318628748844840676481 : Int) * 2958677665575408512563633068102507046802548051690322559715347765169594221476487439502469655681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082E2LogP3 * (q11EdgeS005G016082E2LogY ^ 2)) = q11EdgeS005G016082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E2LogY ^ 2) 3 q11EdgeS005G016082E2LogP3 q11EdgeS005G016082E2LogP4 q11EdgeS005G016082E2LogP3_exact hBridge19
theorem q11EdgeS005G016082E2LogP5_exact : (q11EdgeS005G016082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082E2LogP5 := by
  have hBridge1 : q11EdgeS005G016082E2LogP5 = N3.frac (1775105593742573755767893934845453460496051847341434854748439337203110753699585397813233818965033190845919649) (690036504754659360699245144535610409911758141737131556729233281310937936054067521708546192376708569517770935059165601) := by simp only [q11EdgeS005G016082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E2LogP4 = N3.frac (397538645860042332442935085256726413542141790254621432479118678535318628748844840676481) (2958677665575408512563633068102507046802548051690322559715347765169594221476487439502469655681) := by simp only [q11EdgeS005G016082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge10 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge9.trans hBridge8
  have hInt11 : (2958677665575408512563633068102507046802548051690322559715347765169594221476487439502469655681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (690036504754659360699245144535610409911758141737131556729233281310937936054067521708546192376708569517770935059165601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (397538645860042332442935085256726413542141790254621432479118678535318628748844840676481 : Int) * (4465240328779301565729 : Int) * (690036504754659360699245144535610409911758141737131556729233281310937936054067521708546192376708569517770935059165601 : Int) = (1775105593742573755767893934845453460496051847341434854748439337203110753699585397813233818965033190845919649 : Int) * 2958677665575408512563633068102507046802548051690322559715347765169594221476487439502469655681 * 233224630308100805932321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E2LogP4 * (q11EdgeS005G016082E2LogY ^ 2)) = N3.frac (1775105593742573755767893934845453460496051847341434854748439337203110753699585397813233818965033190845919649) (690036504754659360699245144535610409911758141737131556729233281310937936054067521708546192376708569517770935059165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (690036504754659360699245144535610409911758141737131556729233281310937936054067521708546192376708569517770935059165601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (690036504754659360699245144535610409911758141737131556729233281310937936054067521708546192376708569517770935059165601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1775105593742573755767893934845453460496051847341434854748439337203110753699585397813233818965033190845919649 : Int) * 690036504754659360699245144535610409911758141737131556729233281310937936054067521708546192376708569517770935059165601 = (1775105593742573755767893934845453460496051847341434854748439337203110753699585397813233818965033190845919649 : Int) * 690036504754659360699245144535610409911758141737131556729233281310937936054067521708546192376708569517770935059165601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082E2LogP4 * (q11EdgeS005G016082E2LogY ^ 2)) = q11EdgeS005G016082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E2LogY ^ 2) 4 q11EdgeS005G016082E2LogP4 q11EdgeS005G016082E2LogP5 q11EdgeS005G016082E2LogP4_exact hBridge19
theorem q11EdgeS005G016082E2LogP6_exact : (q11EdgeS005G016082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082E2LogP6 := by
  have hBridge1 : q11EdgeS005G016082E2LogP6 = N3.frac (7926273085021067353307116518334707027387990186929448952463496691903833330371423125243058840350115873459945350891082924456626109121) (160933508720499473412750390795205821426061976114907559993354035699113586195220493213884347997589019901393672895596922540661990241705137289921) := by simp only [q11EdgeS005G016082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082E2LogP5 = N3.frac (1775105593742573755767893934845453460496051847341434854748439337203110753699585397813233818965033190845919649) (690036504754659360699245144535610409911758141737131556729233281310937936054067521708546192376708569517770935059165601) := by simp only [q11EdgeS005G016082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge10 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge9.trans hBridge8
  have hInt11 : (690036504754659360699245144535610409911758141737131556729233281310937936054067521708546192376708569517770935059165601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (160933508720499473412750390795205821426061976114907559993354035699113586195220493213884347997589019901393672895596922540661990241705137289921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1775105593742573755767893934845453460496051847341434854748439337203110753699585397813233818965033190845919649 : Int) * (4465240328779301565729 : Int) * (160933508720499473412750390795205821426061976114907559993354035699113586195220493213884347997589019901393672895596922540661990241705137289921 : Int) = (7926273085021067353307116518334707027387990186929448952463496691903833330371423125243058840350115873459945350891082924456626109121 : Int) * 690036504754659360699245144535610409911758141737131556729233281310937936054067521708546192376708569517770935059165601 * 233224630308100805932321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082E2LogP5 * (q11EdgeS005G016082E2LogY ^ 2)) = N3.frac (7926273085021067353307116518334707027387990186929448952463496691903833330371423125243058840350115873459945350891082924456626109121) (160933508720499473412750390795205821426061976114907559993354035699113586195220493213884347997589019901393672895596922540661990241705137289921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (160933508720499473412750390795205821426061976114907559993354035699113586195220493213884347997589019901393672895596922540661990241705137289921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (160933508720499473412750390795205821426061976114907559993354035699113586195220493213884347997589019901393672895596922540661990241705137289921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7926273085021067353307116518334707027387990186929448952463496691903833330371423125243058840350115873459945350891082924456626109121 : Int) * 160933508720499473412750390795205821426061976114907559993354035699113586195220493213884347997589019901393672895596922540661990241705137289921 = (7926273085021067353307116518334707027387990186929448952463496691903833330371423125243058840350115873459945350891082924456626109121 : Int) * 160933508720499473412750390795205821426061976114907559993354035699113586195220493213884347997589019901393672895596922540661990241705137289921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082E2LogP5 * (q11EdgeS005G016082E2LogY ^ 2)) = q11EdgeS005G016082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E2LogY ^ 2) 5 q11EdgeS005G016082E2LogP5 q11EdgeS005G016082E2LogP6 q11EdgeS005G016082E2LogP5_exact hBridge19
def q11EdgeS005G016082E2LogPositive : QI := ⟨((1218008175913 : Rat) / 1099511627776), ((609004087973 : Rat) / 549755813888)⟩
theorem q11EdgeS005G016082E2LogPositive_exact : logPos q11EdgeS005G016082E2LogArgument q11EdgeS005G016082E2LogK = q11EdgeS005G016082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082E2LogArgument q11EdgeS005G016082E2LogK q11EdgeS005G016082E2LogDown q11EdgeS005G016082E2LogUp q11EdgeS005G016082E2LogY q11EdgeS005G016082E2LogH0 q11EdgeS005G016082E2LogP6 q11EdgeS005G016082E2LogPositive
    q11EdgeS005G016082E2LogDown_exact q11EdgeS005G016082E2LogUp_exact q11EdgeS005G016082E2LogY_exact q11EdgeS005G016082E2LogH0_exact q11EdgeS005G016082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082E2LogDown = N3.frac (208055453167) (274877906944) := by simp only [q11EdgeS005G016082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082E2LogUp = N3.frac (832221812669) (1099511627776) := by simp only [q11EdgeS005G016082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082E2LogY = N3.frac (-66822453777) (482933360111) := by simp only [q11EdgeS005G016082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082E2LogH0 = N3.frac (267379239088723893585356464186765449514145315524583056341089370511731591813732519100013849238835554731144256493891454092) (265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385) := by simp only [q11EdgeS005G016082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082E2LogP6 = N3.frac (7926273085021067353307116518334707027387990186929448952463496691903833330371423125243058840350115873459945350891082924456626109121) (160933508720499473412750390795205821426061976114907559993354035699113586195220493213884347997589019901393672895596922540661990241705137289921) := by simp only [q11EdgeS005G016082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (208055453167 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (482933360111 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-66822453777 : Int) * 1 < (0 : Int) * 482933360111 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G016082E2LogY) = N3.frac (66822453777) (482933360111) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-66822453777) (482933360111))
  have hInt18 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-66822453777 : Int) * (267379239088723893585356464186765449514145315524583056341089370511731591813732519100013849238835554731144256493891454092 : Int) * (128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735 : Int) = (-17866936844935683981022949132188290145299602454302531789549831206846211130203772851402445080821935489326040741882093773917987505484 : Int) * 482933360111 * 265664054330543853869209380646210007816026884568795649340754813304711105380815995857790284065032799264341809997778756385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogH0) = N3.frac (-17866936844935683981022949132188290145299602454302531789549831206846211130203772851402445080821935489326040741882093773917987505484) (128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-17866936844935683981022949132188290145299602454302531789549831206846211130203772851402445080821935489326040741882093773917987505484 : Int) * (128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735 : Int) = (-35733873689871367962045898264376580290599204908605063579099662413692422260407545702804890161643870978652081483764187547835975010968 : Int) * 1 * 128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogH0)) = N3.frac (-35733873689871367962045898264376580290599204908605063579099662413692422260407545702804890161643870978652081483764187547835975010968) (128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (160933508720499473412750390795205821426061976114907559993354035699113586195220493213884347997589019901393672895596922540661990241705137289921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (77720160120843731041425654616857112611115947871704933385746781288995171165509056796307841576626099907819296343266248699632889973727354997512112903741231 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (66822453777 : Int) * (7926273085021067353307116518334707027387990186929448952463496691903833330371423125243058840350115873459945350891082924456626109121 : Int) * (77720160120843731041425654616857112611115947871704933385746781288995171165509056796307841576626099907819296343266248699632889973727354997512112903741231 : Int) = (529653016847699464287568521631574133352471047311022692186073077974536312847856392028263181249386840450871179270865434480976881018109380600017 : Int) * 482933360111 * 160933508720499473412750390795205821426061976114907559993354035699113586195220493213884347997589019901393672895596922540661990241705137289921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G016082E2LogY) * q11EdgeS005G016082E2LogP6) = N3.frac (529653016847699464287568521631574133352471047311022692186073077974536312847856392028263181249386840450871179270865434480976881018109380600017) (77720160120843731041425654616857112611115947871704933385746781288995171165509056796307841576626099907819296343266248699632889973727354997512112903741231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (482933360111 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-66822453777 : Int) * (-66822453777 : Int) * (233224630308100805932321 : Int) = (4465240328779301565729 : Int) * 482933360111 * 482933360111 := by decide +kernel
  have hBridge37 : (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) = N3.frac (4465240328779301565729) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G016082E2LogY ^ 2) = (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogY) := pow_two q11EdgeS005G016082E2LogY
  have hBridge39 : (q11EdgeS005G016082E2LogY ^ 2) = N3.frac (4465240328779301565729) (233224630308100805932321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 233224630308100805932321 - (4465240328779301565729 : Int) * 1) * (233224630308100805932321 : Int) = (228759389979321504366592 : Int) * 1 * 233224630308100805932321 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G016082E2LogY ^ 2)) = N3.frac (228759389979321504366592) (233224630308100805932321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (77720160120843731041425654616857112611115947871704933385746781288995171165509056796307841576626099907819296343266248699632889973727354997512112903741231 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (233224630308100805932321 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (76232156075677828202789473976204387029270605084834772618379715843509257342249453501086690806144556668423505294226394140414647039636425552316699521318912 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (228759389979321504366592 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (529653016847699464287568521631574133352471047311022692186073077974536312847856392028263181249386840450871179270865434480976881018109380600017 : Int) * 233224630308100805932321 * (76232156075677828202789473976204387029270605084834772618379715843509257342249453501086690806144556668423505294226394140414647039636425552316699521318912 : Int) = (529653016847699464287568521631574133352471047311022692186073077974536312847856392028263181249386840450871179270865434480976881018109380600017 : Int) * 77720160120843731041425654616857112611115947871704933385746781288995171165509056796307841576626099907819296343266248699632889973727354997512112903741231 * (228759389979321504366592 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G016082E2LogY) * q11EdgeS005G016082E2LogP6) / ((1 : Rat) - (q11EdgeS005G016082E2LogY ^ 2))) = N3.frac (529653016847699464287568521631574133352471047311022692186073077974536312847856392028263181249386840450871179270865434480976881018109380600017) (76232156075677828202789473976204387029270605084834772618379715843509257342249453501086690806144556668423505294226394140414647039636425552316699521318912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (76232156075677828202789473976204387029270605084834772618379715843509257342249453501086690806144556668423505294226394140414647039636425552316699521318912 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (38116078037838914101394736988102193514635302542417386309189857921754628671124726750543345403072278334211752647113197070207323519818212776158349760659456 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (529653016847699464287568521631574133352471047311022692186073077974536312847856392028263181249386840450871179270865434480976881018109380600017 : Int) * (38116078037838914101394736988102193514635302542417386309189857921754628671124726750543345403072278334211752647113197070207323519818212776158349760659456 : Int) = (529653016847699464287568521631574133352471047311022692186073077974536312847856392028263181249386840450871179270865434480976881018109380600017 : Int) * 1 * 76232156075677828202789473976204387029270605084834772618379715843509257342249453501086690806144556668423505294226394140414647039636425552316699521318912 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G016082E2LogY) * q11EdgeS005G016082E2LogP6) / ((1 : Rat) - (q11EdgeS005G016082E2LogY ^ 2)))) = N3.frac (529653016847699464287568521631574133352471047311022692186073077974536312847856392028263181249386840450871179270865434480976881018109380600017) (38116078037838914101394736988102193514635302542417386309189857921754628671124726750543345403072278334211752647113197070207323519818212776158349760659456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G016082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G016082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G016082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G016082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((832221812669 : Int) * 274877906944 - (208055453167 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G016082E2LogUp - q11EdgeS005G016082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (832221812668 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (208055453167 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (832221812668 : Int) = (1 : Int) * 1099511627776 * (208055453167 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082E2LogUp - q11EdgeS005G016082E2LogDown) / q11EdgeS005G016082E2LogDown) = N3.frac (1) (832221812668) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (38116078037838914101394736988102193514635302542417386309189857921754628671124726750543345403072278334211752647113197070207323519818212776158349760659456 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-35733873689871367962045898264376580290599204908605063579099662413692422260407545702804890161643870978652081483764187547835975010968 : Int) * 38116078037838914101394736988102193514635302542417386309189857921754628671124726750543345403072278334211752647113197070207323519818212776158349760659456 - (529653016847699464287568521631574133352471047311022692186073077974536312847856392028263181249386840450871179270865434480976881018109380600017 : Int) * 128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735) * (14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560 : Int) = (-4087229573650466692687566663630951632042910405280203813640558274500335924360029305940900726679235428085919602142069026389725943129770105759914115077397073 : Int) * 128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735 * 38116078037838914101394736988102193514635302542417386309189857921754628671124726750543345403072278334211752647113197070207323519818212776158349760659456 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082E2LogY) * q11EdgeS005G016082E2LogP6) / ((1 : Rat) - (q11EdgeS005G016082E2LogY ^ 2))))) = N3.frac (-4087229573650466692687566663630951632042910405280203813640558274500335924360029305940900726679235428085919602142069026389725943129770105759914115077397073) (14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G016082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1399487499672697251228043912927565050424060008891171811012086420047333911741544704337996290224344936244156338609560095980627017510415260202499833856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4087229573650466692687566663630951632042910405280203813640558274500335924360029305940900726679235428085919602142069026389725943129770105759914115077397073 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560) * (1399487499672697251228043912927565050424060008891171811012086420047333911741544704337996290224344936244156338609560095980627017510415260202499833856000000000000000000000 : Int) = (1550313042289383221371334704100821998917999599171340961630993869379579401339333623768263714199265377719146834669052455706983468613310286267306391425989818260391061553279 : Int) * 14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082E2LogY) * q11EdgeS005G016082E2LogP6) / ((1 : Rat) - (q11EdgeS005G016082E2LogY ^ 2))))) + ((q11EdgeS005G016082E2LogK : Rat) * L2.lo)) = N3.frac (1550313042289383221371334704100821998917999599171340961630993869379579401339333623768263714199265377719146834669052455706983468613310286267306391425989818260391061553279) (1399487499672697251228043912927565050424060008891171811012086420047333911741544704337996290224344936244156338609560095980627017510415260202499833856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (38116078037838914101394736988102193514635302542417386309189857921754628671124726750543345403072278334211752647113197070207323519818212776158349760659456 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-35733873689871367962045898264376580290599204908605063579099662413692422260407545702804890161643870978652081483764187547835975010968 : Int) * 38116078037838914101394736988102193514635302542417386309189857921754628671124726750543345403072278334211752647113197070207323519818212776158349760659456 + (529653016847699464287568521631574133352471047311022692186073077974536312847856392028263181249386840450871179270865434480976881018109380600017 : Int) * 128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735) * (14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560 : Int) = (-4087229573242633869714838076129523870386598322598801107211070801517059654319636345048051304817472778523891734994898218351159558579417907375969892015383983 : Int) * 128298034418560804007096654518475411591949436082719618276648824002240622227694481118619319599095469790152759209050828267382945558735 * 38116078037838914101394736988102193514635302542417386309189857921754628671124726750543345403072278334211752647113197070207323519818212776158349760659456 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082E2LogY) * q11EdgeS005G016082E2LogP6) / ((1 : Rat) - (q11EdgeS005G016082E2LogY ^ 2))))) = N3.frac (-4087229573242633869714838076129523870386598322598801107211070801517059654319636345048051304817472778523891734994898218351159558579417907375969892015383983) (14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (832221812668 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4087229573242633869714838076129523870386598322598801107211070801517059654319636345048051304817472778523891734994898218351159558579417907375969892015383983 : Int) * 832221812668 + (1 : Int) * 14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560) * (14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560 : Int) = (-4087229573225000722131836443214389602128426721940639119215521261957513715773508879345950874037179675344631355029123431674454402271894000346116603307206063 : Int) * 14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560 * 832221812668 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082E2LogY) * q11EdgeS005G016082E2LogP6) / ((1 : Rat) - (q11EdgeS005G016082E2LogY ^ 2))))) + ((q11EdgeS005G016082E2LogUp - q11EdgeS005G016082E2LogDown) / q11EdgeS005G016082E2LogDown)) = N3.frac (-4087229573225000722131836443214389602128426721940639119215521261957513715773508879345950874037179675344631355029123431674454402271894000346116603307206063) (14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G016082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1399487499672697251228043912927565050424060008891171811012086420047333911741544704337996290224344936244156338609560095980627017510415260202499833856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4087229573225000722131836443214389602128426721940639119215521261957513715773508879345950874037179675344631355029123431674454402271894000346116603307206063 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560) * (1399487499672697251228043912927565050424060008891171811012086420047333911741544704337996290224344936244156338609560095980627017510415260202499833856000000000000000000000 : Int) = (1550313042329958818236519449937623336519905195982673986936866423729524812644245868297482475330439636174347661607043717096965176224027417610943586143440058761569987002241 : Int) * 14674690044567981929036973740419344503134591478830693729038095299875532038383019798959187980182827158671524769138580872029819555130011918820964657853890560 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082E2LogY) * q11EdgeS005G016082E2LogP6) / ((1 : Rat) - (q11EdgeS005G016082E2LogY ^ 2))))) + ((q11EdgeS005G016082E2LogUp - q11EdgeS005G016082E2LogDown) / q11EdgeS005G016082E2LogDown)) + ((q11EdgeS005G016082E2LogK : Rat) * L2.hi)) = N3.frac (1550313042329958818236519449937623336519905195982673986936866423729524812644245868297482475330439636174347661607043717096965176224027417610943586143440058761569987002241) (1399487499672697251228043912927565050424060008891171811012086420047333911741544704337996290224344936244156338609560095980627017510415260202499833856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1399487499672697251228043912927565050424060008891171811012086420047333911741544704337996290224344936244156338609560095980627017510415260202499833856000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1218008175913 : Int) * 1399487499672697251228043912927565050424060008891171811012086420047333911741544704337996290224344936244156338609560095980627017510415260202499833856000000000000000000000 ≤ (1550313042289383221371334704100821998917999599171340961630993869379579401339333623768263714199265377719146834669052455706983468613310286267306391425989818260391061553279 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1550313042289383221371334704100821998917999599171340961630993869379579401339333623768263714199265377719146834669052455706983468613310286267306391425989818260391061553279 : Int) * 1099511627776 < ((1218008175913 : Int)+1) * 1399487499672697251228043912927565050424060008891171811012086420047333911741544704337996290224344936244156338609560095980627017510415260202499833856000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082E2LogY) * q11EdgeS005G016082E2LogP6) / ((1 : Rat) - (q11EdgeS005G016082E2LogY ^ 2))))) + ((q11EdgeS005G016082E2LogK : Rat) * L2.lo))) = N3.frac (1218008175913) 1099511627776 := root129_rdn_cert (1218008175913 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1399487499672697251228043912927565050424060008891171811012086420047333911741544704337996290224344936244156338609560095980627017510415260202499833856000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1218008175946 : Int)-1) * 1399487499672697251228043912927565050424060008891171811012086420047333911741544704337996290224344936244156338609560095980627017510415260202499833856000000000000000000000 < (1550313042329958818236519449937623336519905195982673986936866423729524812644245868297482475330439636174347661607043717096965176224027417610943586143440058761569987002241 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1550313042329958818236519449937623336519905195982673986936866423729524812644245868297482475330439636174347661607043717096965176224027417610943586143440058761569987002241 : Int) * 1099511627776 ≤ (1218008175946 : Int) * 1399487499672697251228043912927565050424060008891171811012086420047333911741544704337996290224344936244156338609560095980627017510415260202499833856000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082E2LogY) * q11EdgeS005G016082E2LogP6) / ((1 : Rat) - (q11EdgeS005G016082E2LogY ^ 2))))) + ((q11EdgeS005G016082E2LogUp - q11EdgeS005G016082E2LogDown) / q11EdgeS005G016082E2LogDown)) + ((q11EdgeS005G016082E2LogK : Rat) * L2.hi))) = N3.frac (1218008175946) 1099511627776 := root129_rup_cert (1218008175946 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G016082E2LogPositive.lo = N3.frac (1218008175913) (1099511627776) := by simp only [q11EdgeS005G016082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G016082E2LogPositive.hi = N3.frac (609004087973) (549755813888) := by simp only [q11EdgeS005G016082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1218008175913 : Int) * 1099511627776 = (1218008175913 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082E2LogY) * q11EdgeS005G016082E2LogP6) / ((1 : Rat) - (q11EdgeS005G016082E2LogY ^ 2))))) + ((q11EdgeS005G016082E2LogK : Rat) * L2.lo))) = q11EdgeS005G016082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1218008175946 : Int) * 549755813888 = (609004087973 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G016082E2LogY * q11EdgeS005G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082E2LogY) * q11EdgeS005G016082E2LogP6) / ((1 : Rat) - (q11EdgeS005G016082E2LogY ^ 2))))) + ((q11EdgeS005G016082E2LogUp - q11EdgeS005G016082E2LogDown) / q11EdgeS005G016082E2LogDown)) + ((q11EdgeS005G016082E2LogK : Rat) * L2.hi))) = q11EdgeS005G016082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G016082E2LogValue : QI := ⟨((1218008175913 : Rat) / 1099511627776), ((609004087973 : Rat) / 549755813888)⟩
theorem q11EdgeS005G016082E2LogValue_exact : logI q11EdgeS005G016082E2LogArgument = q11EdgeS005G016082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082E2LogArgument q11EdgeS005G016082E2LogK q11EdgeS005G016082E2LogPositive q11EdgeS005G016082E2LogValue q11EdgeS005G016082E2LogK_exact q11EdgeS005G016082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082E2LogArgument = N3.frac (85588944937914864641006859442051168093441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28269518635485465554585214488736025000000 < (85588944937914864641006859442051168093441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082E2LogPositive.lo = N3.frac (1218008175913) (1099511627776) := by simp only [q11EdgeS005G016082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082E2LogPositive.hi = N3.frac (609004087973) (549755813888) := by simp only [q11EdgeS005G016082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082E2LogValue.lo = N3.frac (1218008175913) (1099511627776) := by simp only [q11EdgeS005G016082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082E2LogValue.hi = N3.frac (609004087973) (549755813888) := by simp only [q11EdgeS005G016082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1218008175913 : Int) * 1099511627776 = (1218008175913 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082E2LogPositive.lo = q11EdgeS005G016082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (609004087973 : Int) * 549755813888 = (609004087973 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082E2LogPositive.hi = q11EdgeS005G016082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082E2AtanMagnitude : Rat := ((233694774820950310271 : Rat) / 175999139655000000000)
def q11EdgeS005G016082E2AtanReduced : Rat := ((175999139655000000000 : Rat) / 233694774820950310271)
def q11EdgeS005G016082E2AtanRatio : Rat := ((2912234157149069187 : Rat) / 1462776518248801241084)
def q11EdgeS005G016082E2AtanDown : Rat := ((2189011977 : Rat) / 1099511627776)
def q11EdgeS005G016082E2AtanUp : Rat := ((1094505989 : Rat) / 549755813888)
def q11EdgeS005G016082E2AtanIndex : Nat := 3
theorem q11EdgeS005G016082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082E2AtanArgument = q11EdgeS005G016082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082E2AtanArgument = N3.frac (-233694774820950310271) (175999139655000000000) := by simp only [q11EdgeS005G016082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-233694774820950310271 : Int) * 1 < (0 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G016082E2AtanArgument) = N3.frac (233694774820950310271) (175999139655000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-233694774820950310271) (175999139655000000000))
  have hBridge8 : q11EdgeS005G016082E2AtanMagnitude = N3.frac (233694774820950310271) (175999139655000000000) := by simp only [q11EdgeS005G016082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (233694774820950310271 : Int) * 175999139655000000000 = (233694774820950310271 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G016082E2AtanArgument) = q11EdgeS005G016082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G016082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082E2AtanMagnitude = q11EdgeS005G016082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G016082E2AtanMagnitude = N3.frac (233694774820950310271) (175999139655000000000) := by simp only [q11EdgeS005G016082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 175999139655000000000 < (233694774820950310271 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G016082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (233694774820950310271 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (233694774820950310271 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 175999139655000000000 * (233694774820950310271 : Int) = (175999139655000000000 : Int) * 1 * (233694774820950310271 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G016082E2AtanMagnitude) = N3.frac (175999139655000000000) (233694774820950310271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G016082E2AtanReduced = N3.frac (175999139655000000000) (233694774820950310271) := by simp only [q11EdgeS005G016082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (233694774820950310271 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (233694774820950310271 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (175999139655000000000 : Int) * 233694774820950310271 = (175999139655000000000 : Int) * 233694774820950310271 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G016082E2AtanMagnitude) = q11EdgeS005G016082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G016082E2AtanIndex_exact : atIdx q11EdgeS005G016082E2AtanReduced = q11EdgeS005G016082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G016082E2AtanReduced = N3.frac (175999139655000000000) (233694774820950310271) := by simp only [q11EdgeS005G016082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (233694774820950310271 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 233694774820950310271 ≤ (175999139655000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (233694774820950310271 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 233694774820950310271 ≤ (175999139655000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (233694774820950310271 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 233694774820950310271 ≤ (175999139655000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G016082E2AtanIndex]
theorem q11EdgeS005G016082E2AtanRatio_exact : (q11EdgeS005G016082E2AtanReduced - (q11EdgeS005G016082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082E2AtanReduced * ((q11EdgeS005G016082E2AtanIndex : Rat) / 4)) = q11EdgeS005G016082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G016082E2AtanReduced = N3.frac (175999139655000000000) (233694774820950310271) := by simp only [q11EdgeS005G016082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G016082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G016082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G016082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (233694774820950310271 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (934779099283801241084 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((175999139655000000000 : Int) * 4 - (3 : Int) * 233694774820950310271) * (934779099283801241084 : Int) = (2912234157149069187 : Int) * 233694774820950310271 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082E2AtanReduced - ((q11EdgeS005G016082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2912234157149069187) (934779099283801241084) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (233694774820950310271 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (233694774820950310271 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (175999139655000000000 : Int) * (3 : Int) * (233694774820950310271 : Int) = (131999354741250000000 : Int) * 233694774820950310271 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082E2AtanReduced * ((q11EdgeS005G016082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (131999354741250000000) (233694774820950310271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (233694774820950310271 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (233694774820950310271 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 233694774820950310271 + (131999354741250000000 : Int) * 1) * (233694774820950310271 : Int) = (365694129562200310271 : Int) * 1 * 233694774820950310271 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082E2AtanReduced * ((q11EdgeS005G016082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (365694129562200310271) (233694774820950310271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (934779099283801241084 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (233694774820950310271 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1462776518248801241084 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (365694129562200310271 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2912234157149069187 : Int) * 233694774820950310271 * (1462776518248801241084 : Int) = (2912234157149069187 : Int) * 934779099283801241084 * (365694129562200310271 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082E2AtanReduced - ((q11EdgeS005G016082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082E2AtanReduced * ((q11EdgeS005G016082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2912234157149069187) (1462776518248801241084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082E2AtanRatio = N3.frac (2912234157149069187) (1462776518248801241084) := by simp only [q11EdgeS005G016082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1462776518248801241084 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1462776518248801241084 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2912234157149069187 : Int) * 1462776518248801241084 = (2912234157149069187 : Int) * 1462776518248801241084 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082E2AtanReduced - ((q11EdgeS005G016082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082E2AtanReduced * ((q11EdgeS005G016082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082E2AtanDown_exact : rdn q11EdgeS005G016082E2AtanRatio = q11EdgeS005G016082E2AtanDown := by
  have hBridge1 : q11EdgeS005G016082E2AtanRatio = N3.frac (2912234157149069187) (1462776518248801241084) := by simp only [q11EdgeS005G016082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1462776518248801241084 : Nat) := by decide +kernel
  have hInt3 : (2189011977 : Int) * 1462776518248801241084 ≤ (2912234157149069187 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2912234157149069187 : Int) * 1099511627776 < ((2189011977 : Int)+1) * 1462776518248801241084 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082E2AtanRatio) = N3.frac (2189011977) 1099511627776 := root129_rdn_cert (2189011977 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2189011977 : Int) * 1099511627776 = (2189011977 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082E2AtanRatio) = q11EdgeS005G016082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082E2AtanUp_exact : rup q11EdgeS005G016082E2AtanRatio = q11EdgeS005G016082E2AtanUp := by
  have hBridge1 : q11EdgeS005G016082E2AtanRatio = N3.frac (2912234157149069187) (1462776518248801241084) := by simp only [q11EdgeS005G016082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1462776518248801241084 : Nat) := by decide +kernel
  have hInt3 : ((2189011978 : Int)-1) * 1462776518248801241084 < (2912234157149069187 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2912234157149069187 : Int) * 1099511627776 ≤ (2189011978 : Int) * 1462776518248801241084 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082E2AtanRatio) = N3.frac (2189011978) 1099511627776 := root129_rup_cert (2189011978 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082E2AtanUp = N3.frac (1094505989) (549755813888) := by simp only [q11EdgeS005G016082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2189011978 : Int) * 549755813888 = (1094505989 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082E2AtanRatio) = q11EdgeS005G016082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082E2AtanH0 : Rat := ((994164889553621651677114179668471517353436249643101343605767489756352913280109486666489037135488712889181406171147833955117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G016082E2AtanH1 : Rat := ((822353053112665764854658985954373304256185832461356751842574991821107617429248076180663951537842601 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G016082E2AtanH2 : Rat := ((136046838813963336563777047987265792524066397908252001005595181452006086157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G016082E2AtanH3 : Rat := ((16076468449334621405330619761917263970511199601511 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G016082E2AtanH4 : Rat := ((13298140889800001876731175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G016082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082E2AtanP1 : Rat := ((4791773435449448529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G016082E2AtanP2 : Rat := ((22961092656679010268526058210220263841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G016082E2AtanP3 : Rat := ((110024353841167886045592465527362037632746734184329339889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G016082E2AtanP4 : Rat := ((527211775988598769716465581175397838120822164011956386079896885379652073281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G016082E2AtanP5 : Rat := ((2526279383038293004790595491788382638802198615204889279082024219037222425896135321102945653649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G016082E2AtanP6 : Rat := ((12105358438166514560651491557056455667045895700231362019191219358900469952184010716391119410258650595914486532321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G016082E2AtanH6_exact : hsum (-q11EdgeS005G016082E2AtanDown ^ 2) 6 0 = q11EdgeS005G016082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge8 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (-4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082E2AtanH5_exact : hsum (-q11EdgeS005G016082E2AtanDown ^ 2) 5 1 = q11EdgeS005G016082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge8 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (-4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4791773435449448529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH6)) = q11EdgeS005G016082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082E2AtanDown ^ 2) 5 0 q11EdgeS005G016082E2AtanH6 q11EdgeS005G016082E2AtanH5 q11EdgeS005G016082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9ada95e80a64007f : q11EdgeS005G016082E2AtanH4 = N3.frac (13298140889800001876731175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanH4_exact : hsum (-q11EdgeS005G016082E2AtanDown ^ 2) 4 2 = q11EdgeS005G016082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge8 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (-4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E2AtanH4 = N3.frac (13298140889800001876731175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ada95e80a64007f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4791773435449448529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4791773435449448529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH5) = N3.frac (-4791773435449448529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4791773435449448529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298140889800001876731175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH5)) = N3.frac (13298140889800001876731175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298140889800001876731175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298140889800001876731175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH5)) = q11EdgeS005G016082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082E2AtanDown ^ 2) 4 1 q11EdgeS005G016082E2AtanH5 q11EdgeS005G016082E2AtanH4 q11EdgeS005G016082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bc79f563f683beaf : q11EdgeS005G016082E2AtanH3 = N3.frac (16076468449334621405330619761917263970511199601511) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanH3_exact : hsum (-q11EdgeS005G016082E2AtanDown ^ 2) 3 3 = q11EdgeS005G016082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge8 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (-4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E2AtanH3 = N3.frac (16076468449334621405330619761917263970511199601511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc79f563f683beaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082E2AtanH4 = N3.frac (13298140889800001876731175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ada95e80a64007f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4791773435449448529 : Int) * (13298140889800001876731175 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7080186472956415701913994549892243436910175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH4) = N3.frac (-7080186472956415701913994549892243436910175) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7080186472956415701913994549892243436910175 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076468449334621405330619761917263970511199601511 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH4)) = N3.frac (16076468449334621405330619761917263970511199601511) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076468449334621405330619761917263970511199601511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076468449334621405330619761917263970511199601511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH4)) = q11EdgeS005G016082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082E2AtanDown ^ 2) 3 2 q11EdgeS005G016082E2AtanH4 q11EdgeS005G016082E2AtanH3 q11EdgeS005G016082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e51c623c050b5e6 : q11EdgeS005G016082E2AtanH2 = N3.frac (136046838813963336563777047987265792524066397908252001005595181452006086157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanH2_exact : hsum (-q11EdgeS005G016082E2AtanDown ^ 2) 2 4 = q11EdgeS005G016082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge8 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (-4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E2AtanH2 = N3.frac (136046838813963336563777047987265792524066397908252001005595181452006086157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e51c623c050b5e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082E2AtanH3 = N3.frac (16076468449334621405330619761917263970511199601511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc79f563f683beaf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4791773435449448529 : Int) * (16076468449334621405330619761917263970511199601511 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-77034794451362827371913987786638929972430234131753953699209505127319 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH3) = N3.frac (-77034794451362827371913987786638929972430234131753953699209505127319) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-77034794451362827371913987786638929972430234131753953699209505127319 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136046838813963336563777047987265792524066397908252001005595181452006086157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH3)) = N3.frac (136046838813963336563777047987265792524066397908252001005595181452006086157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136046838813963336563777047987265792524066397908252001005595181452006086157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136046838813963336563777047987265792524066397908252001005595181452006086157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH3)) = q11EdgeS005G016082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082E2AtanDown ^ 2) 2 3 q11EdgeS005G016082E2AtanH3 q11EdgeS005G016082E2AtanH2 q11EdgeS005G016082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_afdf33098db9f2a6 : q11EdgeS005G016082E2AtanH1 = N3.frac (822353053112665764854658985954373304256185832461356751842574991821107617429248076180663951537842601) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanH1_exact : hsum (-q11EdgeS005G016082E2AtanDown ^ 2) 1 5 = q11EdgeS005G016082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge8 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (-4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E2AtanH1 = N3.frac (822353053112665764854658985954373304256185832461356751842574991821107617429248076180663951537842601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afdf33098db9f2a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082E2AtanH2 = N3.frac (136046838813963336563777047987265792524066397908252001005595181452006086157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e51c623c050b5e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4791773435449448529 : Int) * (136046838813963336563777047987265792524066397908252001005595181452006086157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-651905628205622474790306968086621951802881984854862345342396815658998766178526058817310913053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH2) = N3.frac (-651905628205622474790306968086621951802881984854862345342396815658998766178526058817310913053) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-651905628205622474790306968086621951802881984854862345342396815658998766178526058817310913053 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822353053112665764854658985954373304256185832461356751842574991821107617429248076180663951537842601 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH2)) = N3.frac (822353053112665764854658985954373304256185832461356751842574991821107617429248076180663951537842601) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822353053112665764854658985954373304256185832461356751842574991821107617429248076180663951537842601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822353053112665764854658985954373304256185832461356751842574991821107617429248076180663951537842601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH2)) = q11EdgeS005G016082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082E2AtanDown ^ 2) 1 4 q11EdgeS005G016082E2AtanH2 q11EdgeS005G016082E2AtanH1 q11EdgeS005G016082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d90adaba495710ef : q11EdgeS005G016082E2AtanH0 = N3.frac (994164889553621651677114179668471517353436249643101343605767489756352913280109486666489037135488712889181406171147833955117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanH0_exact : hsum (-q11EdgeS005G016082E2AtanDown ^ 2) 0 6 = q11EdgeS005G016082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge8 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (-4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082E2AtanH0 = N3.frac (994164889553621651677114179668471517353436249643101343605767489756352913280109486666489037135488712889181406171147833955117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d90adaba495710ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082E2AtanH1 = N3.frac (822353053112665764854658985954373304256185832461356751842574991821107617429248076180663951537842601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afdf33098db9f2a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4791773435449448529 : Int) * (822353053112665764854658985954373304256185832461356751842574991821107617429248076180663951537842601 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1313509838155340414701552688054263500480596149708834036362511796421196374373265924423877364352213641315038359950994643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH1) = N3.frac (-1313509838155340414701552688054263500480596149708834036362511796421196374373265924423877364352213641315038359950994643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1313509838155340414701552688054263500480596149708834036362511796421196374373265924423877364352213641315038359950994643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994164889553621651677114179668471517353436249643101343605767489756352913280109486666489037135488712889181406171147833955117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH1)) = N3.frac (994164889553621651677114179668471517353436249643101343605767489756352913280109486666489037135488712889181406171147833955117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994164889553621651677114179668471517353436249643101343605767489756352913280109486666489037135488712889181406171147833955117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994164889553621651677114179668471517353436249643101343605767489756352913280109486666489037135488712889181406171147833955117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082E2AtanDown ^ 2)) * q11EdgeS005G016082E2AtanH1)) = q11EdgeS005G016082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082E2AtanDown ^ 2) 0 5 q11EdgeS005G016082E2AtanH1 q11EdgeS005G016082E2AtanH0 q11EdgeS005G016082E2AtanH1_exact hBridge33
theorem q11EdgeS005G016082E2AtanP0_exact : (q11EdgeS005G016082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G016082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f1cb1cffc45e3217 : q11EdgeS005G016082E2AtanP1 = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanP1_exact : (q11EdgeS005G016082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G016082E2AtanP1 = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1cb1cffc45e3217
  have hBridge2 : q11EdgeS005G016082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge10 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4791773435449448529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082E2AtanP0 * (q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4791773435449448529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4791773435449448529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082E2AtanP0 * (q11EdgeS005G016082E2AtanDown ^ 2)) = q11EdgeS005G016082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E2AtanDown ^ 2) 0 q11EdgeS005G016082E2AtanP0 q11EdgeS005G016082E2AtanP1 q11EdgeS005G016082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a62211adb8f0441f : q11EdgeS005G016082E2AtanP2 = N3.frac (22961092656679010268526058210220263841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanP2_exact : (q11EdgeS005G016082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G016082E2AtanP2 = N3.frac (22961092656679010268526058210220263841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a62211adb8f0441f
  have hBridge2 : q11EdgeS005G016082E2AtanP1 = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1cb1cffc45e3217
  have hBridge3 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge10 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4791773435449448529 : Int) * (4791773435449448529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22961092656679010268526058210220263841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082E2AtanP1 * (q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (22961092656679010268526058210220263841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22961092656679010268526058210220263841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22961092656679010268526058210220263841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082E2AtanP1 * (q11EdgeS005G016082E2AtanDown ^ 2)) = q11EdgeS005G016082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E2AtanDown ^ 2) 1 q11EdgeS005G016082E2AtanP1 q11EdgeS005G016082E2AtanP2 q11EdgeS005G016082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_084c983a0d85e39f : q11EdgeS005G016082E2AtanP3 = N3.frac (110024353841167886045592465527362037632746734184329339889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanP3_exact : (q11EdgeS005G016082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G016082E2AtanP3 = N3.frac (110024353841167886045592465527362037632746734184329339889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_084c983a0d85e39f
  have hBridge2 : q11EdgeS005G016082E2AtanP2 = N3.frac (22961092656679010268526058210220263841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a62211adb8f0441f
  have hBridge3 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge10 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22961092656679010268526058210220263841 : Int) * (4791773435449448529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (110024353841167886045592465527362037632746734184329339889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082E2AtanP2 * (q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (110024353841167886045592465527362037632746734184329339889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110024353841167886045592465527362037632746734184329339889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (110024353841167886045592465527362037632746734184329339889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082E2AtanP2 * (q11EdgeS005G016082E2AtanDown ^ 2)) = q11EdgeS005G016082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E2AtanDown ^ 2) 2 q11EdgeS005G016082E2AtanP2 q11EdgeS005G016082E2AtanP3 q11EdgeS005G016082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e5452be0b35ca82a : q11EdgeS005G016082E2AtanP4 = N3.frac (527211775988598769716465581175397838120822164011956386079896885379652073281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanP4_exact : (q11EdgeS005G016082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G016082E2AtanP4 = N3.frac (527211775988598769716465581175397838120822164011956386079896885379652073281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5452be0b35ca82a
  have hBridge2 : q11EdgeS005G016082E2AtanP3 = N3.frac (110024353841167886045592465527362037632746734184329339889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_084c983a0d85e39f
  have hBridge3 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge10 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110024353841167886045592465527362037632746734184329339889 : Int) * (4791773435449448529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (527211775988598769716465581175397838120822164011956386079896885379652073281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082E2AtanP3 * (q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (527211775988598769716465581175397838120822164011956386079896885379652073281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (527211775988598769716465581175397838120822164011956386079896885379652073281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (527211775988598769716465581175397838120822164011956386079896885379652073281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082E2AtanP3 * (q11EdgeS005G016082E2AtanDown ^ 2)) = q11EdgeS005G016082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E2AtanDown ^ 2) 3 q11EdgeS005G016082E2AtanP3 q11EdgeS005G016082E2AtanP4 q11EdgeS005G016082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c14ff7216f744579 : q11EdgeS005G016082E2AtanP5 = N3.frac (2526279383038293004790595491788382638802198615204889279082024219037222425896135321102945653649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanP5_exact : (q11EdgeS005G016082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G016082E2AtanP5 = N3.frac (2526279383038293004790595491788382638802198615204889279082024219037222425896135321102945653649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c14ff7216f744579
  have hBridge2 : q11EdgeS005G016082E2AtanP4 = N3.frac (527211775988598769716465581175397838120822164011956386079896885379652073281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5452be0b35ca82a
  have hBridge3 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge10 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (527211775988598769716465581175397838120822164011956386079896885379652073281 : Int) * (4791773435449448529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2526279383038293004790595491788382638802198615204889279082024219037222425896135321102945653649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082E2AtanP4 * (q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (2526279383038293004790595491788382638802198615204889279082024219037222425896135321102945653649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2526279383038293004790595491788382638802198615204889279082024219037222425896135321102945653649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2526279383038293004790595491788382638802198615204889279082024219037222425896135321102945653649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082E2AtanP4 * (q11EdgeS005G016082E2AtanDown ^ 2)) = q11EdgeS005G016082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E2AtanDown ^ 2) 4 q11EdgeS005G016082E2AtanP4 q11EdgeS005G016082E2AtanP5 q11EdgeS005G016082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8f0fa833117f52bd : q11EdgeS005G016082E2AtanP6 = N3.frac (12105358438166514560651491557056455667045895700231362019191219358900469952184010716391119410258650595914486532321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanP6_exact : (q11EdgeS005G016082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G016082E2AtanP6 = N3.frac (12105358438166514560651491557056455667045895700231362019191219358900469952184010716391119410258650595914486532321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8f0fa833117f52bd
  have hBridge2 : q11EdgeS005G016082E2AtanP5 = N3.frac (2526279383038293004790595491788382638802198615204889279082024219037222425896135321102945653649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c14ff7216f744579
  have hBridge3 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2189011977 : Int) * (2189011977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4791773435449448529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082E2AtanDown ^ 2) = (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanDown) := pow_two q11EdgeS005G016082E2AtanDown
  have hBridge10 : (q11EdgeS005G016082E2AtanDown ^ 2) = N3.frac (4791773435449448529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2526279383038293004790595491788382638802198615204889279082024219037222425896135321102945653649 : Int) * (4791773435449448529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12105358438166514560651491557056455667045895700231362019191219358900469952184010716391119410258650595914486532321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082E2AtanP5 * (q11EdgeS005G016082E2AtanDown ^ 2)) = N3.frac (12105358438166514560651491557056455667045895700231362019191219358900469952184010716391119410258650595914486532321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12105358438166514560651491557056455667045895700231362019191219358900469952184010716391119410258650595914486532321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12105358438166514560651491557056455667045895700231362019191219358900469952184010716391119410258650595914486532321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082E2AtanP5 * (q11EdgeS005G016082E2AtanDown ^ 2)) = q11EdgeS005G016082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082E2AtanDown ^ 2) 5 q11EdgeS005G016082E2AtanP5 q11EdgeS005G016082E2AtanP6 q11EdgeS005G016082E2AtanP5_exact hBridge19
def q11EdgeS005G016082E2AtanSeries : QI := ⟨((34201847365808800660333139858276710123988096203708972118266622132682051079892508836329298832057281550362535064557816324474619188544136527383270848077939959447 : Rat) / (5005 * 2 ^ 520)), ((34201847381433152154664680976341624663159340972856711902780917552171578319219714693547136655771346594085825099963659993650425566025226828206789749053210925417 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G016082E2AtanShifted : QI := ⟨((1057530200430834457990100069897939808978858627100197094200766342644893517068731139782889814809678440920493574167884747292241482249102789804266719666736665818215674401790418151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1057530200432324512264803162211948690104395874902821694259391664725324325043197163291326939027681399152816266613273649354944280176648172413449212559568903239929595615493432089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G016082E2AtanPositive : QI := ⟨((1515955686063286257732193351995317805109985548867392367728139704904966469866214131442962610716750528790147825164265583357303410429988727076228984326943868331568728799189458151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1515955686064776312015088104305586781265230803886328034665187173705620047476362091600060309760256185096065901015700060573276302284563328763112043404282183949398604653184885529 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G016082E2AtanValue : QI := ⟨((-508691432745 : Rat) / 549755813888), ((-63586429093 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_8c170bb28ce68985 : q11EdgeS005G016082E2AtanSeries.lo = N3.frac (34201847365808800660333139858276710123988096203708972118266622132682051079892508836329298832057281550362535064557816324474619188544136527383270848077939959447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6fadf42aa28b14a4 : q11EdgeS005G016082E2AtanSeries.hi = N3.frac (34201847381433152154664680976341624663159340972856711902780917552171578319219714693547136655771346594085825099963659993650425566025226828206789749053210925417) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanSeries_exact : atser q11EdgeS005G016082E2AtanRatio = q11EdgeS005G016082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082E2AtanRatio q11EdgeS005G016082E2AtanDown q11EdgeS005G016082E2AtanUp q11EdgeS005G016082E2AtanH0 q11EdgeS005G016082E2AtanP6 q11EdgeS005G016082E2AtanSeries
    q11EdgeS005G016082E2AtanDown_exact q11EdgeS005G016082E2AtanUp_exact q11EdgeS005G016082E2AtanH0_exact q11EdgeS005G016082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082E2AtanDown = N3.frac (2189011977) (1099511627776) := by simp only [q11EdgeS005G016082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082E2AtanUp = N3.frac (1094505989) (549755813888) := by simp only [q11EdgeS005G016082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082E2AtanH0 = N3.frac (994164889553621651677114179668471517353436249643101343605767489756352913280109486666489037135488712889181406171147833955117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d90adaba495710ef
  have hBridge7 : q11EdgeS005G016082E2AtanP6 = N3.frac (12105358438166514560651491557056455667045895700231362019191219358900469952184010716391119410258650595914486532321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8f0fa833117f52bd
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2189011977 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G016082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2189011977 : Int) * (994164889553621651677114179668471517353436249643101343605767489756352913280109486666489037135488712889181406171147833955117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (2176238850345759979247725076090814040770035292574710816577817401353881339009002022184266306828782564262732371834344320365358393436309 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanH0) = N3.frac (2176238850345759979247725076090814040770035292574710816577817401353881339009002022184266306828782564262732371834344320365358393436309) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2189011977 : Int) * (12105358438166514560651491557056455667045895700231362019191219358900469952184010716391119410258650595914486532321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (26498774607024514293611007941310960320332989896499253131032483029867390276259416766076510605493362822314998287055866608617 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanP6) = N3.frac (26498774607024514293611007941310960320332989896499253131032483029867390276259416766076510605493362822314998287055866608617) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (26498774607024514293611007941310960320332989896499253131032483029867390276259416766076510605493362822314998287055866608617 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (26498774607024514293611007941310960320332989896499253131032483029867390276259416766076510605493362822314998287055866608617 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanP6) / (13 : Rat)) = N3.frac (26498774607024514293611007941310960320332989896499253131032483029867390276259416766076510605493362822314998287055866608617) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2176238850345759979247725076090814040770035292574710816577817401353881339009002022184266306828782564262732371834344320365358393436309 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (26498774607024514293611007941310960320332989896499253131032483029867390276259416766076510605493362822314998287055866608617 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (34201847365808800660333139858276710123988096203708972118266622132682051079892508836329298832057281550362535064557816324474619188544136527383270848077939959447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanH0) - ((q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanP6) / (13 : Rat))) = N3.frac (34201847365808800660333139858276710123988096203708972118266622132682051079892508836329298832057281550362535064557816324474619188544136527383270848077939959447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2176238850345759979247725076090814040770035292574710816577817401353881339009002022184266306828782564262732371834344320365358393436309 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (26498774607024514293611007941310960320332989896499253131032483029867390276259416766076510605493362822314998287055866608617 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (34201847365808800660333139858276730528044543612584978198742736942121497736294729140754209727069214548253047784308726203387785418433509709931951881095228594537 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanH0) + ((q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanP6) / (13 : Rat))) = N3.frac (34201847365808800660333139858276730528044543612584978198742736942121497736294729140754209727069214548253047784308726203387785418433509709931951881095228594537) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1094505989 : Int) * 1099511627776 - (2189011977 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G016082E2AtanUp - q11EdgeS005G016082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((34201847365808800660333139858276730528044543612584978198742736942121497736294729140754209727069214548253047784308726203387785418433509709931951881095228594537 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (34201847381433152154664680976341624663159340972856711902780917552171578319219714693547136655771346594085825099963659993650425566025226828206789749053210925417 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanH0) + ((q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G016082E2AtanUp - q11EdgeS005G016082E2AtanDown)) = N3.frac (34201847381433152154664680976341624663159340972856711902780917552171578319219714693547136655771346594085825099963659993650425566025226828206789749053210925417) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G016082E2AtanSeries.lo = N3.frac (34201847365808800660333139858276710123988096203708972118266622132682051079892508836329298832057281550362535064557816324474619188544136527383270848077939959447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c170bb28ce68985
  have hBridge52 : q11EdgeS005G016082E2AtanSeries.hi = N3.frac (34201847381433152154664680976341624663159340972856711902780917552171578319219714693547136655771346594085825099963659993650425566025226828206789749053210925417) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fadf42aa28b14a4
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (34201847365808800660333139858276710123988096203708972118266622132682051079892508836329298832057281550362535064557816324474619188544136527383270848077939959447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (34201847365808800660333139858276710123988096203708972118266622132682051079892508836329298832057281550362535064557816324474619188544136527383270848077939959447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanH0) - ((q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanP6) / (13 : Rat))) = q11EdgeS005G016082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (34201847381433152154664680976341624663159340972856711902780917552171578319219714693547136655771346594085825099963659993650425566025226828206789749053210925417 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (34201847381433152154664680976341624663159340972856711902780917552171578319219714693547136655771346594085825099963659993650425566025226828206789749053210925417 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanH0) + ((q11EdgeS005G016082E2AtanDown * q11EdgeS005G016082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G016082E2AtanUp - q11EdgeS005G016082E2AtanDown)) = q11EdgeS005G016082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4f379b69ed2d66f3 : q11EdgeS005G016082E2AtanShifted.lo = N3.frac (1057530200430834457990100069897939808978858627100197094200766342644893517068731139782889814809678440920493574167884747292241482249102789804266719666736665818215674401790418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eca75c3e02956f18 : q11EdgeS005G016082E2AtanShifted.hi = N3.frac (1057530200432324512264803162211948690104395874902821694259391664725324325043197163291326939027681399152816266613273649354944280176648172413449212559568903239929595615493432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanShifted_exact : atanS q11EdgeS005G016082E2AtanReduced = q11EdgeS005G016082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082E2AtanReduced q11EdgeS005G016082E2AtanRatio q11EdgeS005G016082E2AtanIndex q11EdgeS005G016082E2AtanSeries q11EdgeS005G016082E2AtanShifted
    q11EdgeS005G016082E2AtanIndex_exact q11EdgeS005G016082E2AtanRatio_exact q11EdgeS005G016082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082E2AtanSeries.lo = N3.frac (34201847365808800660333139858276710123988096203708972118266622132682051079892508836329298832057281550362535064557816324474619188544136527383270848077939959447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c170bb28ce68985
  have hBridge9 : q11EdgeS005G016082E2AtanSeries.hi = N3.frac (34201847381433152154664680976341624663159340972856711902780917552171578319219714693547136655771346594085825099963659993650425566025226828206789749053210925417) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fadf42aa28b14a4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (34201847365808800660333139858276710123988096203708972118266622132682051079892508836329298832057281550362535064557816324474619188544136527383270848077939959447 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1057530200430834457990100069897939808978858627100197094200766342644893517068731139782889814809678440920493574167884747292241482249102789804266719666736665818215674401790418151 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G016082E2AtanSeries.lo) = N3.frac (1057530200430834457990100069897939808978858627100197094200766342644893517068731139782889814809678440920493574167884747292241482249102789804266719666736665818215674401790418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (34201847381433152154664680976341624663159340972856711902780917552171578319219714693547136655771346594085825099963659993650425566025226828206789749053210925417 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1057530200432324512264803162211948690104395874902821694259391664725324325043197163291326939027681399152816266613273649354944280176648172413449212559568903239929595615493432089 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G016082E2AtanSeries.hi) = N3.frac (1057530200432324512264803162211948690104395874902821694259391664725324325043197163291326939027681399152816266613273649354944280176648172413449212559568903239929595615493432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082E2AtanShifted.lo = N3.frac (1057530200430834457990100069897939808978858627100197094200766342644893517068731139782889814809678440920493574167884747292241482249102789804266719666736665818215674401790418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f379b69ed2d66f3
  have hBridge21 : q11EdgeS005G016082E2AtanShifted.hi = N3.frac (1057530200432324512264803162211948690104395874902821694259391664725324325043197163291326939027681399152816266613273649354944280176648172413449212559568903239929595615493432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eca75c3e02956f18
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1057530200430834457990100069897939808978858627100197094200766342644893517068731139782889814809678440920493574167884747292241482249102789804266719666736665818215674401790418151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1057530200430834457990100069897939808978858627100197094200766342644893517068731139782889814809678440920493574167884747292241482249102789804266719666736665818215674401790418151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G016082E2AtanSeries.lo) = q11EdgeS005G016082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1057530200432324512264803162211948690104395874902821694259391664725324325043197163291326939027681399152816266613273649354944280176648172413449212559568903239929595615493432089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1057530200432324512264803162211948690104395874902821694259391664725324325043197163291326939027681399152816266613273649354944280176648172413449212559568903239929595615493432089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G016082E2AtanSeries.hi) = q11EdgeS005G016082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5e82ac9ebbdeb06a : q11EdgeS005G016082E2AtanPositive.lo = N3.frac (1515955686063286257732193351995317805109985548867392367728139704904966469866214131442962610716750528790147825164265583357303410429988727076228984326943868331568728799189458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_406253209eefa48e : q11EdgeS005G016082E2AtanPositive.hi = N3.frac (1515955686064776312015088104305586781265230803886328034665187173705620047476362091600060309760256185096065901015700060573276302284563328763112043404282183949398604653184885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082E2AtanPositive_exact : atanP q11EdgeS005G016082E2AtanMagnitude = q11EdgeS005G016082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082E2AtanMagnitude q11EdgeS005G016082E2AtanReduced q11EdgeS005G016082E2AtanShifted q11EdgeS005G016082E2AtanPositive
    q11EdgeS005G016082E2AtanReduced_exact q11EdgeS005G016082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082E2AtanMagnitude = N3.frac (233694774820950310271) (175999139655000000000) := by simp only [q11EdgeS005G016082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 175999139655000000000 < (233694774820950310271 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G016082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G016082E2AtanShifted.lo = N3.frac (1057530200430834457990100069897939808978858627100197094200766342644893517068731139782889814809678440920493574167884747292241482249102789804266719666736665818215674401790418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f379b69ed2d66f3
  have hBridge24 : q11EdgeS005G016082E2AtanShifted.hi = N3.frac (1057530200432324512264803162211948690104395874902821694259391664725324325043197163291326939027681399152816266613273649354944280176648172413449212559568903239929595615493432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eca75c3e02956f18
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1057530200432324512264803162211948690104395874902821694259391664725324325043197163291326939027681399152816266613273649354944280176648172413449212559568903239929595615493432089 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1515955686063286257732193351995317805109985548867392367728139704904966469866214131442962610716750528790147825164265583357303410429988727076228984326943868331568728799189458151 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082E2AtanShifted.hi) = N3.frac (1515955686063286257732193351995317805109985548867392367728139704904966469866214131442962610716750528790147825164265583357303410429988727076228984326943868331568728799189458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1057530200430834457990100069897939808978858627100197094200766342644893517068731139782889814809678440920493574167884747292241482249102789804266719666736665818215674401790418151 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1515955686064776312015088104305586781265230803886328034665187173705620047476362091600060309760256185096065901015700060573276302284563328763112043404282183949398604653184885529 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082E2AtanShifted.lo) = N3.frac (1515955686064776312015088104305586781265230803886328034665187173705620047476362091600060309760256185096065901015700060573276302284563328763112043404282183949398604653184885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G016082E2AtanPositive.lo = N3.frac (1515955686063286257732193351995317805109985548867392367728139704904966469866214131442962610716750528790147825164265583357303410429988727076228984326943868331568728799189458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e82ac9ebbdeb06a
  have hBridge46 : q11EdgeS005G016082E2AtanPositive.hi = N3.frac (1515955686064776312015088104305586781265230803886328034665187173705620047476362091600060309760256185096065901015700060573276302284563328763112043404282183949398604653184885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_406253209eefa48e
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1515955686063286257732193351995317805109985548867392367728139704904966469866214131442962610716750528790147825164265583357303410429988727076228984326943868331568728799189458151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1515955686063286257732193351995317805109985548867392367728139704904966469866214131442962610716750528790147825164265583357303410429988727076228984326943868331568728799189458151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082E2AtanShifted.hi) = q11EdgeS005G016082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1515955686064776312015088104305586781265230803886328034665187173705620047476362091600060309760256185096065901015700060573276302284563328763112043404282183949398604653184885529 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1515955686064776312015088104305586781265230803886328034665187173705620047476362091600060309760256185096065901015700060573276302284563328763112043404282183949398604653184885529 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082E2AtanShifted.lo) = q11EdgeS005G016082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G016082E2AtanValue_exact : atanI q11EdgeS005G016082E2AtanArgument = q11EdgeS005G016082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082E2AtanArgument q11EdgeS005G016082E2AtanMagnitude q11EdgeS005G016082E2AtanPositive q11EdgeS005G016082E2AtanValue
    q11EdgeS005G016082E2AtanMagnitude_exact q11EdgeS005G016082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082E2AtanArgument = N3.frac (-233694774820950310271) (175999139655000000000) := by simp only [q11EdgeS005G016082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-233694774820950310271 : Int) * 1 < (0 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082E2AtanPositive.lo = N3.frac (1515955686063286257732193351995317805109985548867392367728139704904966469866214131442962610716750528790147825164265583357303410429988727076228984326943868331568728799189458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e82ac9ebbdeb06a
  have hBridge10 : q11EdgeS005G016082E2AtanPositive.hi = N3.frac (1515955686064776312015088104305586781265230803886328034665187173705620047476362091600060309760256185096065901015700060573276302284563328763112043404282183949398604653184885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_406253209eefa48e
  have hBridge11 : (-q11EdgeS005G016082E2AtanPositive.hi) = N3.frac (-1515955686064776312015088104305586781265230803886328034665187173705620047476362091600060309760256185096065901015700060573276302284563328763112043404282183949398604653184885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1515955686064776312015088104305586781265230803886328034665187173705620047476362091600060309760256185096065901015700060573276302284563328763112043404282183949398604653184885529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1017382865490 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1515955686064776312015088104305586781265230803886328034665187173705620047476362091600060309760256185096065901015700060573276302284563328763112043404282183949398604653184885529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1614590331772223708540501593868234046095776352627507048605433031985054950192487731298629408067450920946308312490570147331521931605660502599690895958116901513598569328983146496 rfl
  have hInt14 : (-1515955686064776312015088104305586781265230803886328034665187173705620047476362091600060309760256185096065901015700060573276302284563328763112043404282183949398604653184885529 : Int) * 1099511627776 < ((-1017382865490 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23741667479795297401099849393979329588652991417046878530954297747060014908051883420447273141664109707710472915273668208591305295555136623500032100365786486401430671016853503 rfl
  have hBridge15 : (rdn (-q11EdgeS005G016082E2AtanPositive.hi)) = N3.frac (-1017382865490) 1099511627776 := root129_rdn_cert (-1017382865490 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G016082E2AtanPositive.lo) = N3.frac (-1515955686063286257732193351995317805109985548867392367728139704904966469866214131442962610716750528790147825164265583357303410429988727076228984326943868331568728799189458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1515955686063286257732193351995317805109985548867392367728139704904966469866214131442962610716750528790147825164265583357303410429988727076228984326943868331568728799189458151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1017382865488 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-1515955686063286257732193351995317805109985548867392367728139704904966469866214131442962610716750528790147825164265583357303410429988727076228984326943868331568728799189458151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1614590342580414208551078723452661096781535865560199661856235273064671593628431871768615133241518491804848715426665362304740467476072617259124046313804142384109038974558797823 rfl
  have hInt19 : (-1515955686063286257732193351995317805109985548867392367728139704904966469866214131442962610716750528790147825164265583357303410429988727076228984326943868331568728799189458151 : Int) * 1099511627776 ≤ (-1017382865488 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23741656671604797390522719809552278902893478484354265280152056667443371472107742950461547967596538849170069979178453235372769425143021964066881744678545615890961025441202176 rfl
  have hBridge20 : (rup (-q11EdgeS005G016082E2AtanPositive.lo)) = N3.frac (-1017382865488) 1099511627776 := root129_rup_cert (-1017382865488 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G016082E2AtanValue.lo = N3.frac (-508691432745) (549755813888) := by simp only [q11EdgeS005G016082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G016082E2AtanValue.hi = N3.frac (-63586429093) (68719476736) := by simp only [q11EdgeS005G016082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1017382865490 : Int) * 549755813888 = (-508691432745 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G016082E2AtanPositive.hi)) = q11EdgeS005G016082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1017382865488 : Int) * 68719476736 = (-63586429093 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G016082E2AtanPositive.lo)) = q11EdgeS005G016082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G016082E2 : EV := ⟨⟨((-191599904713 : Rat) / 549755813888), ((-47899976175 : Rat) / 137438953472)⟩, ⟨((1218008175913 : Rat) / 2199023255552), ((609004087973 : Rat) / 1099511627776)⟩, ⟨((-508691432745 : Rat) / 549755813888), ((-63586429093 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G016082E2AtU_exact : edge q11EdgeS005G016082E2U q11EdgeS005G016082Y = q11EdgeS005G016082E2 := by
  refine q11Edge082_exact q11EdgeS005G016082E2U q11EdgeS005G016082Y q11EdgeS005G016082E2LogArgument q11EdgeS005G016082E2AtanArgument q11EdgeS005G016082E2LogValue q11EdgeS005G016082E2AtanValue q11EdgeS005G016082E2
    q11EdgeS005G016082E2LogArgument_exact q11EdgeS005G016082E2AtanArgument_exact q11EdgeS005G016082E2LogValue_exact q11EdgeS005G016082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082E2U = N3.frac (-233694774820950310271) (168135417552297605000) := by simp only [q11EdgeS005G016082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (168135417552297605000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-233694774820950310271 : Int) * 1 < (0 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G016082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082E2LogValue.lo = N3.frac (1218008175913) (1099511627776) := by simp only [q11EdgeS005G016082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082E2LogValue.hi = N3.frac (609004087973) (549755813888) := by simp only [q11EdgeS005G016082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1218008175913 : Int) * (2199023255552 : Int) = (1218008175913 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.lo) = N3.frac (1218008175913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (609004087973 : Int) * (1099511627776 : Int) = (609004087973 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.hi) = N3.frac (609004087973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082E2AtanValue.lo = N3.frac (-508691432745) (549755813888) := by simp only [q11EdgeS005G016082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082E2AtanValue.hi = N3.frac (-63586429093) (68719476736) := by simp only [q11EdgeS005G016082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((609004087973 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-490507539803 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.hi) - (1 : Rat)) = N3.frac (-490507539803) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-233694774820950310271 : Int) * (-490507539803 : Int) * (184866846639724181282336276480000 : Int) = (114629049062240406513537732216613 : Int) * 168135417552297605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.hi) - (1 : Rat))) = N3.frac (114629049062240406513537732216613) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (-508691432745 : Int) * (288854447874569033253650432 : Int) = (-279778920353091546884296875 : Int) * 33627083510459521 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082E2AtanValue.lo) = N3.frac (-279778920353091546884296875) (288854447874569033253650432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((114629049062240406513537732216613 : Int) * 288854447874569033253650432 + (-279778920353091546884296875 : Int) * 184866846639724181282336276480000) * (184866846639724181282336276480000 : Int) = (-64429459963738183492412267783387 : Int) * 184866846639724181282336276480000 * 288854447874569033253650432 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082E2AtanValue.lo)) = N3.frac (-64429459963738183492412267783387) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1218008175913 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-981015079639 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.lo) - (1 : Rat)) = N3.frac (-981015079639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-233694774820950310271 : Int) * (-981015079639 : Int) * (369733693279448362564672552960000 : Int) = (229258098132192740596166824672169 : Int) * 168135417552297605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.lo) - (1 : Rat))) = N3.frac (229258098132192740596166824672169) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (36106805984321129156706304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (-63586429093 : Int) * (36106805984321129156706304 : Int) = (-34972365044067693696609375 : Int) * 33627083510459521 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082E2AtanValue.hi) = N3.frac (-34972365044067693696609375) (36106805984321129156706304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (36106805984321129156706304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((229258098132192740596166824672169 : Int) * 36106805984321129156706304 + (-34972365044067693696609375 : Int) * 369733693279448362564672552960000) * (369733693279448362564672552960000 : Int) = (-128858919919060442857113175327831 : Int) * 369733693279448362564672552960000 * 36106805984321129156706304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082E2AtanValue.hi)) = N3.frac (-128858919919060442857113175327831) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (184866846639724181282336276480000 : Nat) := by decide +kernel
  have hInt79 : (-383199809426 : Int) * 184866846639724181282336276480000 ≤ (-64429459963738183492412267783387 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-64429459963738183492412267783387 : Int) * 1099511627776 < ((-383199809426 : Int)+1) * 184866846639724181282336276480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082E2AtanValue.lo))) = N3.frac (-383199809426) 1099511627776 := root129_rdn_cert (-383199809426 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (369733693279448362564672552960000 : Nat) := by decide +kernel
  have hInt83 : ((-383199809400 : Int)-1) * 369733693279448362564672552960000 < (-128858919919060442857113175327831 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-128858919919060442857113175327831 : Int) * 1099511627776 ≤ (-383199809400 : Int) * 369733693279448362564672552960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082E2AtanValue.hi))) = N3.frac (-383199809400) 1099511627776 := root129_rup_cert (-383199809400 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082E2.g.lo = N3.frac (-191599904713) (549755813888) := by simp only [q11EdgeS005G016082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-383199809426 : Int) * 549755813888 = (-191599904713 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082E2AtanValue.lo))) = q11EdgeS005G016082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082E2.g.hi = N3.frac (-47899976175) (137438953472) := by simp only [q11EdgeS005G016082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-383199809400 : Int) * 137438953472 = (-47899976175 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082E2AtanValue.hi))) = q11EdgeS005G016082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082E2.l.lo = N3.frac (1218008175913) (2199023255552) := by simp only [q11EdgeS005G016082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1218008175913 : Int) * 2199023255552 = (1218008175913 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.lo) = q11EdgeS005G016082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082E2.l.hi = N3.frac (609004087973) (1099511627776) := by simp only [q11EdgeS005G016082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (609004087973 : Int) * 1099511627776 = (609004087973 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082E2LogValue.hi) = q11EdgeS005G016082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082E2.a.lo = N3.frac (-508691432745) (549755813888) := by simp only [q11EdgeS005G016082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-508691432745 : Int) * 549755813888 = (-508691432745 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082E2AtanValue.lo = q11EdgeS005G016082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082E2.a.hi = N3.frac (-63586429093) (68719476736) := by simp only [q11EdgeS005G016082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-63586429093 : Int) * 68719476736 = (-63586429093 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082E2AtanValue.hi = q11EdgeS005G016082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082E2_exact : edge (q11EdgeS005G016082X - 2) q11EdgeS005G016082Y = q11EdgeS005G016082E2 := by
  rw [q11EdgeS005G016082E2U_exact]
  exact q11EdgeS005G016082E2AtU_exact

end Li2Lean.P0.Q11Data
end
