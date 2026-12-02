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

def q11EdgeS005G016082F02U : Rat := ((522914604164388912229 : Rat) / 168135417552297605000)
def q11EdgeS005G016082F02LogArgument : Rat := ((304415380407699735426485299095833865748441 : Rat) / 28269518635485465554585214488736025000000)
def q11EdgeS005G016082F02AtanArgument : Rat := ((522914604164388912229 : Rat) / 175999139655000000000)
theorem q11EdgeS005G016082F02U_exact : q11EdgeS005G016082X + frequencyEdge 2 = q11EdgeS005G016082F02U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 2 + (5 : Int) * 168135417552297605000) * (168135417552297605000 : Int) = (522914604164388912229 : Int) * 168135417552297605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X + frequencyEdge 2) = N3.frac (522914604164388912229) (168135417552297605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082F02U = N3.frac (522914604164388912229) (168135417552297605000) := by simp only [q11EdgeS005G016082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (522914604164388912229 : Int) * 168135417552297605000 = (522914604164388912229 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X + frequencyEdge 2) = q11EdgeS005G016082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082F02LogArgument_exact : q11EdgeS005G016082F02U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082F02LogArgument := by
  have hBridge1 : q11EdgeS005G016082F02U = N3.frac (522914604164388912229) (168135417552297605000) := by simp only [q11EdgeS005G016082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (522914604164388912229 : Int) * (522914604164388912229 : Int) * (28269518635485465554585214488736025000000 : Int) = (273439683248399541907460299095833865748441 : Int) * 168135417552297605000 * 168135417552297605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F02U * q11EdgeS005G016082F02U) = N3.frac (273439683248399541907460299095833865748441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02U ^ 2) = (q11EdgeS005G016082F02U * q11EdgeS005G016082F02U) := pow_two q11EdgeS005G016082F02U
  have hBridge8 : (q11EdgeS005G016082F02U ^ 2) = N3.frac (273439683248399541907460299095833865748441) (28269518635485465554585214488736025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((273439683248399541907460299095833865748441 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 28269518635485465554585214488736025000000) * (28269518635485465554585214488736025000000 : Int) = (304415380407699735426485299095833865748441 : Int) * 28269518635485465554585214488736025000000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082F02U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (304415380407699735426485299095833865748441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082F02LogArgument = N3.frac (304415380407699735426485299095833865748441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (304415380407699735426485299095833865748441 : Int) * 28269518635485465554585214488736025000000 = (304415380407699735426485299095833865748441 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082F02U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082F02AtanArgument_exact : q11EdgeS005G016082F02U / q11EdgeS005G016082Y = q11EdgeS005G016082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G016082F02U = N3.frac (522914604164388912229) (168135417552297605000) := by simp only [q11EdgeS005G016082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (522914604164388912229 : Int) * 33627083510459521 * (175999139655000000000 : Int) = (522914604164388912229 : Int) * 168135417552297605000 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F02U / q11EdgeS005G016082Y) = N3.frac (522914604164388912229) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082F02AtanArgument = N3.frac (522914604164388912229) (175999139655000000000) := by simp only [q11EdgeS005G016082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (522914604164388912229 : Int) * 175999139655000000000 = (522914604164388912229 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082F02U / q11EdgeS005G016082Y) = q11EdgeS005G016082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082F02LogK : Int := 4
def q11EdgeS005G016082F02LogDown : Rat := ((369996849287 : Rat) / 549755813888)
def q11EdgeS005G016082F02LogUp : Rat := ((739993698575 : Rat) / 1099511627776)
def q11EdgeS005G016082F02LogY : Rat := ((-179758964601 : Rat) / 919752663175)
theorem q11EdgeS005G016082F02LogK_exact : logRed q11EdgeS005G016082F02LogArgument = q11EdgeS005G016082F02LogK := by
  have hBridge1 : q11EdgeS005G016082F02LogArgument = N3.frac (304415380407699735426485299095833865748441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28269518635485465554585214488736025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1034525779175945646835032951450670661161 : Int) * 304415380407699735426485299095833865748441 + (-11140110401954473446877586107281743709183 : Int) * 28269518635485465554585214488736025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082F02LogArgument.num = (304415380407699735426485299095833865748441 : Int) ∧ q11EdgeS005G016082F02LogArgument.den = (28269518635485465554585214488736025000000 : Nat) := N3.canonical hInt2 (1034525779175945646835032951450670661161) (-11140110401954473446877586107281743709183) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 304415380407699735426485299095833865748441 := by decide +kernel
  have hInt6 : (304415380407699735426485299095833865748441 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 304415380407699735426485299095833865748441 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28269518635485465554585214488736025000000 := by decide +kernel
  have hInt9 : (28269518635485465554585214488736025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28269518635485465554585214488736025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (226156149083883724436681715909888200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (304415380407699735426485299095833865748441 : Int) * 1 * (226156149083883724436681715909888200000000 : Int) = (304415380407699735426485299095833865748441 : Int) * 28269518635485465554585214488736025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F02LogArgument / pow2z (3 : Int)) = N3.frac (304415380407699735426485299095833865748441) (226156149083883724436681715909888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (226156149083883724436681715909888200000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 226156149083883724436681715909888200000000 < (304415380407699735426485299095833865748441 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G016082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 134 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 304415380407699735426485299095833865748441 : Int) - (Nat.log2 28269518635485465554585214488736025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G016082F02LogArgument (3) he hBridge42
theorem q11EdgeS005G016082F02LogDown_exact : rdn (q11EdgeS005G016082F02LogArgument / pow2z q11EdgeS005G016082F02LogK) = q11EdgeS005G016082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G016082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G016082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F02LogArgument = N3.frac (304415380407699735426485299095833865748441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (452312298167767448873363431819776400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (304415380407699735426485299095833865748441 : Int) * 1 * (452312298167767448873363431819776400000000 : Int) = (304415380407699735426485299095833865748441 : Int) * 28269518635485465554585214488736025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F02LogArgument / pow2z q11EdgeS005G016082F02LogK) = N3.frac (304415380407699735426485299095833865748441) (452312298167767448873363431819776400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (452312298167767448873363431819776400000000 : Nat) := by decide +kernel
  have hInt17 : (739993698574 : Int) * 452312298167767448873363431819776400000000 ≤ (304415380407699735426485299095833865748441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (304415380407699735426485299095833865748441 : Int) * 1099511627776 < ((739993698574 : Int)+1) * 452312298167767448873363431819776400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082F02LogArgument / pow2z q11EdgeS005G016082F02LogK)) = N3.frac (739993698574) 1099511627776 := root129_rdn_cert (739993698574 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082F02LogDown = N3.frac (369996849287) (549755813888) := by simp only [q11EdgeS005G016082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (739993698574 : Int) * 549755813888 = (369996849287 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082F02LogArgument / pow2z q11EdgeS005G016082F02LogK)) = q11EdgeS005G016082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082F02LogUp_exact : rup (q11EdgeS005G016082F02LogArgument / pow2z q11EdgeS005G016082F02LogK) = q11EdgeS005G016082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G016082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G016082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F02LogArgument = N3.frac (304415380407699735426485299095833865748441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (452312298167767448873363431819776400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (304415380407699735426485299095833865748441 : Int) * 1 * (452312298167767448873363431819776400000000 : Int) = (304415380407699735426485299095833865748441 : Int) * 28269518635485465554585214488736025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F02LogArgument / pow2z q11EdgeS005G016082F02LogK) = N3.frac (304415380407699735426485299095833865748441) (452312298167767448873363431819776400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (452312298167767448873363431819776400000000 : Nat) := by decide +kernel
  have hInt17 : ((739993698575 : Int)-1) * 452312298167767448873363431819776400000000 < (304415380407699735426485299095833865748441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (304415380407699735426485299095833865748441 : Int) * 1099511627776 ≤ (739993698575 : Int) * 452312298167767448873363431819776400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082F02LogArgument / pow2z q11EdgeS005G016082F02LogK)) = N3.frac (739993698575) 1099511627776 := root129_rup_cert (739993698575 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082F02LogUp = N3.frac (739993698575) (1099511627776) := by simp only [q11EdgeS005G016082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (739993698575 : Int) * 1099511627776 = (739993698575 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082F02LogArgument / pow2z q11EdgeS005G016082F02LogK)) = q11EdgeS005G016082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082F02LogY_exact : logCoordinate q11EdgeS005G016082F02LogDown = q11EdgeS005G016082F02LogY := by
  have hBridge1 : q11EdgeS005G016082F02LogDown = N3.frac (369996849287) (549755813888) := by simp only [q11EdgeS005G016082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((369996849287 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-179758964601 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082F02LogDown - (1 : Rat)) = N3.frac (-179758964601) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((369996849287 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (919752663175 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082F02LogDown + (1 : Rat)) = N3.frac (919752663175) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-179758964601 : Int) * 549755813888 * (919752663175 : Int) = (-179758964601 : Int) * 549755813888 * (919752663175 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082F02LogDown - (1 : Rat)) / (q11EdgeS005G016082F02LogDown + (1 : Rat))) = N3.frac (-179758964601) (919752663175) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082F02LogDown = ((q11EdgeS005G016082F02LogDown - (1 : Rat)) / (q11EdgeS005G016082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082F02LogDown = N3.frac (-179758964601) (919752663175) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-179758964601 : Int) * 919752663175 = (-179758964601 : Int) * 919752663175 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082F02LogDown = q11EdgeS005G016082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082F02LogH0 : Rat := ((33792840940068167550849823609441830341481396042440161481952291453552984309901073426539490664022896465383753996989494695132 : Rat) / 33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125)
def q11EdgeS005G016082F02LogH1 : Rat := ((40362105861990555391098269298029125280122991679911912410904409862954234044708107940474453829467821 : Rat) / 118298819829000908927995698900809227390268310721000745572782309605604247088059947015855560302734375)
def q11EdgeS005G016082F02LogH2 : Rat := ((9584973165049928754754491805310788739638569081972268724028904794806148832 : Rat) / 46614072713341328712569354178438094517042362558527190506094054846923828125)
def q11EdgeS005G016082F02LogH3 : Rat := ((8113029037630011568721923180506075277270370798807 : Rat) / 55102961586570129916315860912420866546166780078125)
def q11EdgeS005G016082F02LogH4 : Rat := ((9596214143782367151689684 : Rat) / 83748551180332995106981875)
def q11EdgeS005G016082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082F02LogP1 : Rat := ((32313285354423571089201 : Rat) / 845944961417505001080625)
def q11EdgeS005G016082F02LogP2 : Rat := ((1044148410396404852262292414191914921498818401 : Rat) / 715622877747664024887218972888582682417750390625)
def q11EdgeS005G016082F02LogP3 : Rat := ((33739865537506801326340765189420206864902257598886177875546071187601 : Rat) / 605377567705731541721679924395299928792757955305547928650572140869140625)
def q11EdgeS005G016082F02LogP4 : Rat := ((1090245902933339092569051861364188675602266879215069324968485794185717657291342439176196801 : Rat) / 512116103155848090597383977925581070953542470653682881267455885738546524190735701367340087890625)
def q11EdgeS005G016082F02LogP5 : Rat := ((35229426967976168382829595905821222653653273324400108471292652546728034084174466891807587871524290326152301846001 : Rat) / 433222037125456924123816276945929680575750504323263203509603303524020428748133852562972104027356428575482273101806640625)
def q11EdgeS005G016082F02LogP6 : Rat := ((1138378526489039115578678195049836988000874717003286368465247311141105760273013644141559263213270337269759119319348154797677966536135201 : Rat) / 366481999481307576863316176547200486081005053488947197465320822240701850690904589704297386515765789622188812702267934693806953489780426025390625)
theorem q11EdgeS005G016082F02LogH6_exact : hsum (q11EdgeS005G016082F02LogY ^ 2) 6 0 = q11EdgeS005G016082F02LogH6 := by
  have hBridge1 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge8 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082F02LogH5_exact : hsum (q11EdgeS005G016082F02LogY ^ 2) 5 1 = q11EdgeS005G016082F02LogH5 := by
  have hBridge1 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge8 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32313285354423571089201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 845944961417505001080625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH6)) = q11EdgeS005G016082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F02LogY ^ 2) 5 0 q11EdgeS005G016082F02LogH6 q11EdgeS005G016082F02LogH5 q11EdgeS005G016082F02LogH6_exact hBridge32
theorem q11EdgeS005G016082F02LogH4_exact : hsum (q11EdgeS005G016082F02LogY ^ 2) 4 2 = q11EdgeS005G016082F02LogH4 := by
  have hBridge1 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge8 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F02LogH4 = N3.frac (9596214143782367151689684) (83748551180332995106981875) := by simp only [q11EdgeS005G016082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9305394575592555011886875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32313285354423571089201 : Int) * (1 : Int) * (9305394575592555011886875 : Int) = (32313285354423571089201 : Int) * 845944961417505001080625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH5) = N3.frac (32313285354423571089201) (9305394575592555011886875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9305394575592555011886875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (83748551180332995106981875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9305394575592555011886875 + (32313285354423571089201 : Int) * 9) * (83748551180332995106981875 : Int) = (9596214143782367151689684 : Int) * 9 * 9305394575592555011886875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH5)) = N3.frac (9596214143782367151689684) (83748551180332995106981875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83748551180332995106981875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (83748551180332995106981875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9596214143782367151689684 : Int) * 83748551180332995106981875 = (9596214143782367151689684 : Int) * 83748551180332995106981875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH5)) = q11EdgeS005G016082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F02LogY ^ 2) 4 1 q11EdgeS005G016082F02LogH5 q11EdgeS005G016082F02LogH4 q11EdgeS005G016082F02LogH5_exact hBridge32
theorem q11EdgeS005G016082F02LogH3_exact : hsum (q11EdgeS005G016082F02LogY ^ 2) 3 3 = q11EdgeS005G016082F02LogH3 := by
  have hBridge1 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge8 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F02LogH3 = N3.frac (8113029037630011568721923180506075277270370798807) (55102961586570129916315860912420866546166780078125) := by simp only [q11EdgeS005G016082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F02LogH4 = N3.frac (9596214143782367151689684) (83748551180332995106981875) := by simp only [q11EdgeS005G016082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (83748551180332995106981875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7871851655224304273759408701774409506595254296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32313285354423571089201 : Int) * (9596214143782367151689684 : Int) * (7871851655224304273759408701774409506595254296875 : Int) = (34453911772243899280359211247380824382159500276 : Int) * 845944961417505001080625 * 83748551180332995106981875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH4) = N3.frac (34453911772243899280359211247380824382159500276) (7871851655224304273759408701774409506595254296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7871851655224304273759408701774409506595254296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (55102961586570129916315860912420866546166780078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7871851655224304273759408701774409506595254296875 + (34453911772243899280359211247380824382159500276 : Int) * 7) * (55102961586570129916315860912420866546166780078125 : Int) = (8113029037630011568721923180506075277270370798807 : Int) * 7 * 7871851655224304273759408701774409506595254296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH4)) = N3.frac (8113029037630011568721923180506075277270370798807) (55102961586570129916315860912420866546166780078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55102961586570129916315860912420866546166780078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55102961586570129916315860912420866546166780078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8113029037630011568721923180506075277270370798807 : Int) * 55102961586570129916315860912420866546166780078125 = (8113029037630011568721923180506075277270370798807 : Int) * 55102961586570129916315860912420866546166780078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH4)) = q11EdgeS005G016082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F02LogY ^ 2) 3 2 q11EdgeS005G016082F02LogH4 q11EdgeS005G016082F02LogH3 q11EdgeS005G016082F02LogH4_exact hBridge32
theorem q11EdgeS005G016082F02LogH2_exact : hsum (q11EdgeS005G016082F02LogY ^ 2) 2 4 = q11EdgeS005G016082F02LogH2 := by
  have hBridge1 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge8 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F02LogH2 = N3.frac (9584973165049928754754491805310788739638569081972268724028904794806148832) (46614072713341328712569354178438094517042362558527190506094054846923828125) := by simp only [q11EdgeS005G016082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F02LogH3 = N3.frac (8113029037630011568721923180506075277270370798807) (55102961586570129916315860912420866546166780078125) := by simp only [q11EdgeS005G016082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (55102961586570129916315860912420866546166780078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46614072713341328712569354178438094517042362558527190506094054846923828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32313285354423571089201 : Int) * (8113029037630011568721923180506075277270370798807 : Int) * (46614072713341328712569354178438094517042362558527190506094054846923828125 : Int) = (262158622381663012240620969623169836230096570266830622810093825421383207 : Int) * 845944961417505001080625 * 55102961586570129916315860912420866546166780078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH3) = N3.frac (262158622381663012240620969623169836230096570266830622810093825421383207) (46614072713341328712569354178438094517042362558527190506094054846923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46614072713341328712569354178438094517042362558527190506094054846923828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (46614072713341328712569354178438094517042362558527190506094054846923828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46614072713341328712569354178438094517042362558527190506094054846923828125 + (262158622381663012240620969623169836230096570266830622810093825421383207 : Int) * 5) * (46614072713341328712569354178438094517042362558527190506094054846923828125 : Int) = (9584973165049928754754491805310788739638569081972268724028904794806148832 : Int) * 5 * 46614072713341328712569354178438094517042362558527190506094054846923828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH3)) = N3.frac (9584973165049928754754491805310788739638569081972268724028904794806148832) (46614072713341328712569354178438094517042362558527190506094054846923828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46614072713341328712569354178438094517042362558527190506094054846923828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46614072713341328712569354178438094517042362558527190506094054846923828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9584973165049928754754491805310788739638569081972268724028904794806148832 : Int) * 46614072713341328712569354178438094517042362558527190506094054846923828125 = (9584973165049928754754491805310788739638569081972268724028904794806148832 : Int) * 46614072713341328712569354178438094517042362558527190506094054846923828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH3)) = q11EdgeS005G016082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F02LogY ^ 2) 2 3 q11EdgeS005G016082F02LogH3 q11EdgeS005G016082F02LogH2 q11EdgeS005G016082F02LogH3_exact hBridge32
theorem q11EdgeS005G016082F02LogH1_exact : hsum (q11EdgeS005G016082F02LogY ^ 2) 1 5 = q11EdgeS005G016082F02LogH1 := by
  have hBridge1 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge8 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F02LogH1 = N3.frac (40362105861990555391098269298029125280122991679911912410904409862954234044708107940474453829467821) (118298819829000908927995698900809227390268310721000745572782309605604247088059947015855560302734375) := by simp only [q11EdgeS005G016082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F02LogH2 = N3.frac (9584973165049928754754491805310788739638569081972268724028904794806148832) (46614072713341328712569354178438094517042362558527190506094054846923828125) := by simp only [q11EdgeS005G016082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46614072713341328712569354178438094517042362558527190506094054846923828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39432939943000302975998566300269742463422770240333581857594103201868082362686649005285186767578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32313285354423571089201 : Int) * (9584973165049928754754491805310788739638569081972268724028904794806148832 : Int) * (39432939943000302975998566300269742463422770240333581857594103201868082362686649005285186767578125 : Int) = (309721972996750805033234332586460938900073813192776851103435553695383894007152978396422353963232 : Int) * 845944961417505001080625 * 46614072713341328712569354178438094517042362558527190506094054846923828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH2) = N3.frac (309721972996750805033234332586460938900073813192776851103435553695383894007152978396422353963232) (39432939943000302975998566300269742463422770240333581857594103201868082362686649005285186767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39432939943000302975998566300269742463422770240333581857594103201868082362686649005285186767578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (118298819829000908927995698900809227390268310721000745572782309605604247088059947015855560302734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39432939943000302975998566300269742463422770240333581857594103201868082362686649005285186767578125 + (309721972996750805033234332586460938900073813192776851103435553695383894007152978396422353963232 : Int) * 3) * (118298819829000908927995698900809227390268310721000745572782309605604247088059947015855560302734375 : Int) = (40362105861990555391098269298029125280122991679911912410904409862954234044708107940474453829467821 : Int) * 3 * 39432939943000302975998566300269742463422770240333581857594103201868082362686649005285186767578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH2)) = N3.frac (40362105861990555391098269298029125280122991679911912410904409862954234044708107940474453829467821) (118298819829000908927995698900809227390268310721000745572782309605604247088059947015855560302734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118298819829000908927995698900809227390268310721000745572782309605604247088059947015855560302734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (118298819829000908927995698900809227390268310721000745572782309605604247088059947015855560302734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40362105861990555391098269298029125280122991679911912410904409862954234044708107940474453829467821 : Int) * 118298819829000908927995698900809227390268310721000745572782309605604247088059947015855560302734375 = (40362105861990555391098269298029125280122991679911912410904409862954234044708107940474453829467821 : Int) * 118298819829000908927995698900809227390268310721000745572782309605604247088059947015855560302734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH2)) = q11EdgeS005G016082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F02LogY ^ 2) 1 4 q11EdgeS005G016082F02LogH2 q11EdgeS005G016082F02LogH1 q11EdgeS005G016082F02LogH2_exact hBridge32
theorem q11EdgeS005G016082F02LogH0_exact : hsum (q11EdgeS005G016082F02LogY ^ 2) 0 6 = q11EdgeS005G016082F02LogH0 := by
  have hBridge1 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge8 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F02LogH0 = N3.frac (33792840940068167550849823609441830341481396042440161481952291453552984309901073426539490664022896465383753996989494695132) (33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125) := by simp only [q11EdgeS005G016082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F02LogH1 = N3.frac (40362105861990555391098269298029125280122991679911912410904409862954234044708107940474453829467821) (118298819829000908927995698900809227390268310721000745572782309605604247088059947015855560302734375) := by simp only [q11EdgeS005G016082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (118298819829000908927995698900809227390268310721000745572782309605604247088059947015855560302734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32313285354423571089201 : Int) * (40362105861990555391098269298029125280122991679911912410904409862954234044708107940474453829467821 : Int) * (33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 : Int) = (434744081407984393315970284605244937148607209548894811712837082203411296294766779190638653916451465071618968150383367007 : Int) * 845944961417505001080625 * 118298819829000908927995698900809227390268310721000745572782309605604247088059947015855560302734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH1) = N3.frac (434744081407984393315970284605244937148607209548894811712837082203411296294766779190638653916451465071618968150383367007) (33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 + (434744081407984393315970284605244937148607209548894811712837082203411296294766779190638653916451465071618968150383367007 : Int) * 1) * (33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 : Int) = (33792840940068167550849823609441830341481396042440161481952291453552984309901073426539490664022896465383753996989494695132 : Int) * 1 * 33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH1)) = N3.frac (33792840940068167550849823609441830341481396042440161481952291453552984309901073426539490664022896465383753996989494695132) (33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (33792840940068167550849823609441830341481396042440161481952291453552984309901073426539490664022896465383753996989494695132 : Int) * 33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 = (33792840940068167550849823609441830341481396042440161481952291453552984309901073426539490664022896465383753996989494695132 : Int) * 33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082F02LogY ^ 2) * q11EdgeS005G016082F02LogH1)) = q11EdgeS005G016082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F02LogY ^ 2) 0 5 q11EdgeS005G016082F02LogH1 q11EdgeS005G016082F02LogH0 q11EdgeS005G016082F02LogH1_exact hBridge32
theorem q11EdgeS005G016082F02LogP0_exact : (q11EdgeS005G016082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082F02LogP0 := by
  have hBridge1 : q11EdgeS005G016082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082F02LogP1_exact : (q11EdgeS005G016082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082F02LogP1 := by
  have hBridge1 : q11EdgeS005G016082F02LogP1 = N3.frac (32313285354423571089201) (845944961417505001080625) := by simp only [q11EdgeS005G016082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge10 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (32313285354423571089201 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 1 * 845944961417505001080625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F02LogP0 * (q11EdgeS005G016082F02LogY ^ 2)) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32313285354423571089201 : Int) * 845944961417505001080625 = (32313285354423571089201 : Int) * 845944961417505001080625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F02LogP0 * (q11EdgeS005G016082F02LogY ^ 2)) = q11EdgeS005G016082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F02LogY ^ 2) 0 q11EdgeS005G016082F02LogP0 q11EdgeS005G016082F02LogP1 q11EdgeS005G016082F02LogP0_exact hBridge19
theorem q11EdgeS005G016082F02LogP2_exact : (q11EdgeS005G016082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082F02LogP2 := by
  have hBridge1 : q11EdgeS005G016082F02LogP2 = N3.frac (1044148410396404852262292414191914921498818401) (715622877747664024887218972888582682417750390625) := by simp only [q11EdgeS005G016082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F02LogP1 = N3.frac (32313285354423571089201) (845944961417505001080625) := by simp only [q11EdgeS005G016082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge10 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge9.trans hBridge8
  have hInt11 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (715622877747664024887218972888582682417750390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32313285354423571089201 : Int) * (32313285354423571089201 : Int) * (715622877747664024887218972888582682417750390625 : Int) = (1044148410396404852262292414191914921498818401 : Int) * 845944961417505001080625 * 845944961417505001080625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F02LogP1 * (q11EdgeS005G016082F02LogY ^ 2)) = N3.frac (1044148410396404852262292414191914921498818401) (715622877747664024887218972888582682417750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (715622877747664024887218972888582682417750390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (715622877747664024887218972888582682417750390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1044148410396404852262292414191914921498818401 : Int) * 715622877747664024887218972888582682417750390625 = (1044148410396404852262292414191914921498818401 : Int) * 715622877747664024887218972888582682417750390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F02LogP1 * (q11EdgeS005G016082F02LogY ^ 2)) = q11EdgeS005G016082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F02LogY ^ 2) 1 q11EdgeS005G016082F02LogP1 q11EdgeS005G016082F02LogP2 q11EdgeS005G016082F02LogP1_exact hBridge19
theorem q11EdgeS005G016082F02LogP3_exact : (q11EdgeS005G016082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082F02LogP3 := by
  have hBridge1 : q11EdgeS005G016082F02LogP3 = N3.frac (33739865537506801326340765189420206864902257598886177875546071187601) (605377567705731541721679924395299928792757955305547928650572140869140625) := by simp only [q11EdgeS005G016082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F02LogP2 = N3.frac (1044148410396404852262292414191914921498818401) (715622877747664024887218972888582682417750390625) := by simp only [q11EdgeS005G016082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge10 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge9.trans hBridge8
  have hInt11 : (715622877747664024887218972888582682417750390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (605377567705731541721679924395299928792757955305547928650572140869140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1044148410396404852262292414191914921498818401 : Int) * (32313285354423571089201 : Int) * (605377567705731541721679924395299928792757955305547928650572140869140625 : Int) = (33739865537506801326340765189420206864902257598886177875546071187601 : Int) * 715622877747664024887218972888582682417750390625 * 845944961417505001080625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F02LogP2 * (q11EdgeS005G016082F02LogY ^ 2)) = N3.frac (33739865537506801326340765189420206864902257598886177875546071187601) (605377567705731541721679924395299928792757955305547928650572140869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (605377567705731541721679924395299928792757955305547928650572140869140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (605377567705731541721679924395299928792757955305547928650572140869140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33739865537506801326340765189420206864902257598886177875546071187601 : Int) * 605377567705731541721679924395299928792757955305547928650572140869140625 = (33739865537506801326340765189420206864902257598886177875546071187601 : Int) * 605377567705731541721679924395299928792757955305547928650572140869140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F02LogP2 * (q11EdgeS005G016082F02LogY ^ 2)) = q11EdgeS005G016082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F02LogY ^ 2) 2 q11EdgeS005G016082F02LogP2 q11EdgeS005G016082F02LogP3 q11EdgeS005G016082F02LogP2_exact hBridge19
theorem q11EdgeS005G016082F02LogP4_exact : (q11EdgeS005G016082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082F02LogP4 := by
  have hBridge1 : q11EdgeS005G016082F02LogP4 = N3.frac (1090245902933339092569051861364188675602266879215069324968485794185717657291342439176196801) (512116103155848090597383977925581070953542470653682881267455885738546524190735701367340087890625) := by simp only [q11EdgeS005G016082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F02LogP3 = N3.frac (33739865537506801326340765189420206864902257598886177875546071187601) (605377567705731541721679924395299928792757955305547928650572140869140625) := by simp only [q11EdgeS005G016082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge10 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge9.trans hBridge8
  have hInt11 : (605377567705731541721679924395299928792757955305547928650572140869140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (512116103155848090597383977925581070953542470653682881267455885738546524190735701367340087890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33739865537506801326340765189420206864902257598886177875546071187601 : Int) * (32313285354423571089201 : Int) * (512116103155848090597383977925581070953542470653682881267455885738546524190735701367340087890625 : Int) = (1090245902933339092569051861364188675602266879215069324968485794185717657291342439176196801 : Int) * 605377567705731541721679924395299928792757955305547928650572140869140625 * 845944961417505001080625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F02LogP3 * (q11EdgeS005G016082F02LogY ^ 2)) = N3.frac (1090245902933339092569051861364188675602266879215069324968485794185717657291342439176196801) (512116103155848090597383977925581070953542470653682881267455885738546524190735701367340087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (512116103155848090597383977925581070953542470653682881267455885738546524190735701367340087890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (512116103155848090597383977925581070953542470653682881267455885738546524190735701367340087890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1090245902933339092569051861364188675602266879215069324968485794185717657291342439176196801 : Int) * 512116103155848090597383977925581070953542470653682881267455885738546524190735701367340087890625 = (1090245902933339092569051861364188675602266879215069324968485794185717657291342439176196801 : Int) * 512116103155848090597383977925581070953542470653682881267455885738546524190735701367340087890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F02LogP3 * (q11EdgeS005G016082F02LogY ^ 2)) = q11EdgeS005G016082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F02LogY ^ 2) 3 q11EdgeS005G016082F02LogP3 q11EdgeS005G016082F02LogP4 q11EdgeS005G016082F02LogP3_exact hBridge19
theorem q11EdgeS005G016082F02LogP5_exact : (q11EdgeS005G016082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082F02LogP5 := by
  have hBridge1 : q11EdgeS005G016082F02LogP5 = N3.frac (35229426967976168382829595905821222653653273324400108471292652546728034084174466891807587871524290326152301846001) (433222037125456924123816276945929680575750504323263203509603303524020428748133852562972104027356428575482273101806640625) := by simp only [q11EdgeS005G016082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F02LogP4 = N3.frac (1090245902933339092569051861364188675602266879215069324968485794185717657291342439176196801) (512116103155848090597383977925581070953542470653682881267455885738546524190735701367340087890625) := by simp only [q11EdgeS005G016082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge10 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge9.trans hBridge8
  have hInt11 : (512116103155848090597383977925581070953542470653682881267455885738546524190735701367340087890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (433222037125456924123816276945929680575750504323263203509603303524020428748133852562972104027356428575482273101806640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1090245902933339092569051861364188675602266879215069324968485794185717657291342439176196801 : Int) * (32313285354423571089201 : Int) * (433222037125456924123816276945929680575750504323263203509603303524020428748133852562972104027356428575482273101806640625 : Int) = (35229426967976168382829595905821222653653273324400108471292652546728034084174466891807587871524290326152301846001 : Int) * 512116103155848090597383977925581070953542470653682881267455885738546524190735701367340087890625 * 845944961417505001080625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F02LogP4 * (q11EdgeS005G016082F02LogY ^ 2)) = N3.frac (35229426967976168382829595905821222653653273324400108471292652546728034084174466891807587871524290326152301846001) (433222037125456924123816276945929680575750504323263203509603303524020428748133852562972104027356428575482273101806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (433222037125456924123816276945929680575750504323263203509603303524020428748133852562972104027356428575482273101806640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (433222037125456924123816276945929680575750504323263203509603303524020428748133852562972104027356428575482273101806640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35229426967976168382829595905821222653653273324400108471292652546728034084174466891807587871524290326152301846001 : Int) * 433222037125456924123816276945929680575750504323263203509603303524020428748133852562972104027356428575482273101806640625 = (35229426967976168382829595905821222653653273324400108471292652546728034084174466891807587871524290326152301846001 : Int) * 433222037125456924123816276945929680575750504323263203509603303524020428748133852562972104027356428575482273101806640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F02LogP4 * (q11EdgeS005G016082F02LogY ^ 2)) = q11EdgeS005G016082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F02LogY ^ 2) 4 q11EdgeS005G016082F02LogP4 q11EdgeS005G016082F02LogP5 q11EdgeS005G016082F02LogP4_exact hBridge19
theorem q11EdgeS005G016082F02LogP6_exact : (q11EdgeS005G016082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082F02LogP6 := by
  have hBridge1 : q11EdgeS005G016082F02LogP6 = N3.frac (1138378526489039115578678195049836988000874717003286368465247311141105760273013644141559263213270337269759119319348154797677966536135201) (366481999481307576863316176547200486081005053488947197465320822240701850690904589704297386515765789622188812702267934693806953489780426025390625) := by simp only [q11EdgeS005G016082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F02LogP5 = N3.frac (35229426967976168382829595905821222653653273324400108471292652546728034084174466891807587871524290326152301846001) (433222037125456924123816276945929680575750504323263203509603303524020428748133852562972104027356428575482273101806640625) := by simp only [q11EdgeS005G016082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge10 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge9.trans hBridge8
  have hInt11 : (433222037125456924123816276945929680575750504323263203509603303524020428748133852562972104027356428575482273101806640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (366481999481307576863316176547200486081005053488947197465320822240701850690904589704297386515765789622188812702267934693806953489780426025390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (35229426967976168382829595905821222653653273324400108471292652546728034084174466891807587871524290326152301846001 : Int) * (32313285354423571089201 : Int) * (366481999481307576863316176547200486081005053488947197465320822240701850690904589704297386515765789622188812702267934693806953489780426025390625 : Int) = (1138378526489039115578678195049836988000874717003286368465247311141105760273013644141559263213270337269759119319348154797677966536135201 : Int) * 433222037125456924123816276945929680575750504323263203509603303524020428748133852562972104027356428575482273101806640625 * 845944961417505001080625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F02LogP5 * (q11EdgeS005G016082F02LogY ^ 2)) = N3.frac (1138378526489039115578678195049836988000874717003286368465247311141105760273013644141559263213270337269759119319348154797677966536135201) (366481999481307576863316176547200486081005053488947197465320822240701850690904589704297386515765789622188812702267934693806953489780426025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (366481999481307576863316176547200486081005053488947197465320822240701850690904589704297386515765789622188812702267934693806953489780426025390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (366481999481307576863316176547200486081005053488947197465320822240701850690904589704297386515765789622188812702267934693806953489780426025390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1138378526489039115578678195049836988000874717003286368465247311141105760273013644141559263213270337269759119319348154797677966536135201 : Int) * 366481999481307576863316176547200486081005053488947197465320822240701850690904589704297386515765789622188812702267934693806953489780426025390625 = (1138378526489039115578678195049836988000874717003286368465247311141105760273013644141559263213270337269759119319348154797677966536135201 : Int) * 366481999481307576863316176547200486081005053488947197465320822240701850690904589704297386515765789622188812702267934693806953489780426025390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F02LogP5 * (q11EdgeS005G016082F02LogY ^ 2)) = q11EdgeS005G016082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F02LogY ^ 2) 5 q11EdgeS005G016082F02LogP5 q11EdgeS005G016082F02LogP6 q11EdgeS005G016082F02LogP5_exact hBridge19
def q11EdgeS005G016082F02LogPositive : QI := ⟨((81659663661 : Rat) / 34359738368), ((1306554619965 : Rat) / 549755813888)⟩
theorem q11EdgeS005G016082F02LogPositive_exact : logPos q11EdgeS005G016082F02LogArgument q11EdgeS005G016082F02LogK = q11EdgeS005G016082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082F02LogArgument q11EdgeS005G016082F02LogK q11EdgeS005G016082F02LogDown q11EdgeS005G016082F02LogUp q11EdgeS005G016082F02LogY q11EdgeS005G016082F02LogH0 q11EdgeS005G016082F02LogP6 q11EdgeS005G016082F02LogPositive
    q11EdgeS005G016082F02LogDown_exact q11EdgeS005G016082F02LogUp_exact q11EdgeS005G016082F02LogY_exact q11EdgeS005G016082F02LogH0_exact q11EdgeS005G016082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F02LogDown = N3.frac (369996849287) (549755813888) := by simp only [q11EdgeS005G016082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082F02LogUp = N3.frac (739993698575) (1099511627776) := by simp only [q11EdgeS005G016082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082F02LogY = N3.frac (-179758964601) (919752663175) := by simp only [q11EdgeS005G016082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082F02LogH0 = N3.frac (33792840940068167550849823609441830341481396042440161481952291453552984309901073426539490664022896465383753996989494695132) (33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125) := by simp only [q11EdgeS005G016082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082F02LogP6 = N3.frac (1138378526489039115578678195049836988000874717003286368465247311141105760273013644141559263213270337269759119319348154797677966536135201) (366481999481307576863316176547200486081005053488947197465320822240701850690904589704297386515765789622188812702267934693806953489780426025390625) := by simp only [q11EdgeS005G016082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (369996849287 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (919752663175 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-179758964601 : Int) * 1 < (0 : Int) * 919752663175 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G016082F02LogY) = N3.frac (179758964601) (919752663175) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-179758964601) (919752663175))
  have hInt18 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-179758964601 : Int) * (33792840940068167550849823609441830341481396042440161481952291453552984309901073426539490664022896465383753996989494695132 : Int) * (30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875 : Int) = (-6074566098312937293300150309676748029723002013093062481494985659770065742241415471893214076202661829974406256625326837471110475022332 : Int) * 919752663175 * 33358096858660183157533853324836585404332788832891266670239454371349573013606306647348852010106445000312135028839111328125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogH0) = N3.frac (-6074566098312937293300150309676748029723002013093062481494985659770065742241415471893214076202661829974406256625326837471110475022332) (30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6074566098312937293300150309676748029723002013093062481494985659770065742241415471893214076202661829974406256625326837471110475022332 : Int) * (30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875 : Int) = (-12149132196625874586600300619353496059446004026186124962989971319540131484482830943786428152405323659948812513250653674942220950044664 : Int) * 1 * 30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogH0)) = N3.frac (-12149132196625874586600300619353496059446004026186124962989971319540131484482830943786428152405323659948812513250653674942220950044664) (30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (366481999481307576863316176547200486081005053488947197465320822240701850690904589704297386515765789622188812702267934693806953489780426025390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (337072795028631612451341066341346123163658916727092510295681435961666298054110710130358206990067919129564937555602201297035923651558906982839107513427734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (179758964601 : Int) * (1138378526489039115578678195049836988000874717003286368465247311141105760273013644141559263213270337269759119319348154797677966536135201 : Int) * (337072795028631612451341066341346123163658916727092510295681435961666298054110710130358206990067919129564937555602201297035923651558906982839107513427734375 : Int) = (204633745245681723191811961294334220556869700010829647109610234102124463276913851752832562628897904070717960517523640172670461903566790183909019801 : Int) * 919752663175 * 366481999481307576863316176547200486081005053488947197465320822240701850690904589704297386515765789622188812702267934693806953489780426025390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G016082F02LogY) * q11EdgeS005G016082F02LogP6) = N3.frac (204633745245681723191811961294334220556869700010829647109610234102124463276913851752832562628897904070717960517523640172670461903566790183909019801) (337072795028631612451341066341346123163658916727092510295681435961666298054110710130358206990067919129564937555602201297035923651558906982839107513427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (919752663175 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-179758964601 : Int) * (-179758964601 : Int) * (845944961417505001080625 : Int) = (32313285354423571089201 : Int) * 919752663175 * 919752663175 := by decide +kernel
  have hBridge37 : (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) = N3.frac (32313285354423571089201) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G016082F02LogY ^ 2) = (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogY) := pow_two q11EdgeS005G016082F02LogY
  have hBridge39 : (q11EdgeS005G016082F02LogY ^ 2) = N3.frac (32313285354423571089201) (845944961417505001080625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 845944961417505001080625 - (32313285354423571089201 : Int) * 1) * (845944961417505001080625 : Int) = (813631676063081429991424 : Int) * 1 * 845944961417505001080625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G016082F02LogY ^ 2)) = N3.frac (813631676063081429991424) (845944961417505001080625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (337072795028631612451341066341346123163658916727092510295681435961666298054110710130358206990067919129564937555602201297035923651558906982839107513427734375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (845944961417505001080625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (324197336331268756729029358412688490422378257620094179502662695890795101860237834424569310988260600378595973218540902464554619901050880000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (813631676063081429991424 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (204633745245681723191811961294334220556869700010829647109610234102124463276913851752832562628897904070717960517523640172670461903566790183909019801 : Int) * 845944961417505001080625 * (324197336331268756729029358412688490422378257620094179502662695890795101860237834424569310988260600378595973218540902464554619901050880000000000000000000000 : Int) = (204633745245681723191811961294334220556869700010829647109610234102124463276913851752832562628897904070717960517523640172670461903566790183909019801 : Int) * 337072795028631612451341066341346123163658916727092510295681435961666298054110710130358206990067919129564937555602201297035923651558906982839107513427734375 * (813631676063081429991424 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G016082F02LogY) * q11EdgeS005G016082F02LogP6) / ((1 : Rat) - (q11EdgeS005G016082F02LogY ^ 2))) = N3.frac (204633745245681723191811961294334220556869700010829647109610234102124463276913851752832562628897904070717960517523640172670461903566790183909019801) (324197336331268756729029358412688490422378257620094179502662695890795101860237834424569310988260600378595973218540902464554619901050880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (324197336331268756729029358412688490422378257620094179502662695890795101860237834424569310988260600378595973218540902464554619901050880000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (162098668165634378364514679206344245211189128810047089751331347945397550930118917212284655494130300189297986609270451232277309950525440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (204633745245681723191811961294334220556869700010829647109610234102124463276913851752832562628897904070717960517523640172670461903566790183909019801 : Int) * (162098668165634378364514679206344245211189128810047089751331347945397550930118917212284655494130300189297986609270451232277309950525440000000000000000000000 : Int) = (204633745245681723191811961294334220556869700010829647109610234102124463276913851752832562628897904070717960517523640172670461903566790183909019801 : Int) * 1 * 324197336331268756729029358412688490422378257620094179502662695890795101860237834424569310988260600378595973218540902464554619901050880000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G016082F02LogY) * q11EdgeS005G016082F02LogP6) / ((1 : Rat) - (q11EdgeS005G016082F02LogY ^ 2)))) = N3.frac (204633745245681723191811961294334220556869700010829647109610234102124463276913851752832562628897904070717960517523640172670461903566790183909019801) (162098668165634378364514679206344245211189128810047089751331347945397550930118917212284655494130300189297986609270451232277309950525440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G016082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G016082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G016082F02LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G016082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((739993698575 : Int) * 549755813888 - (369996849287 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G016082F02LogUp - q11EdgeS005G016082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (739993698574 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (369996849287 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (739993698574 : Int) = (1 : Int) * 1099511627776 * (369996849287 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082F02LogUp - q11EdgeS005G016082F02LogDown) / q11EdgeS005G016082F02LogDown) = N3.frac (1) (739993698574) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (162098668165634378364514679206344245211189128810047089751331347945397550930118917212284655494130300189297986609270451232277309950525440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2496319489750769426813526059777701376252312583674725182170502758359122284323831325069183694609606622915188993782764948977070573238091776000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-12149132196625874586600300619353496059446004026186124962989971319540131484482830943786428152405323659948812513250653674942220950044664 : Int) * 162098668165634378364514679206344245211189128810047089751331347945397550930118917212284655494130300189297986609270451232277309950525440000000000000000000000 - (204633745245681723191811961294334220556869700010829647109610234102124463276913851752832562628897904070717960517523640172670461903566790183909019801 : Int) * 30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875) * (2496319489750769426813526059777701376252312583674725182170502758359122284323831325069183694609606622915188993782764948977070573238091776000000000000000000000 : Int) = (-988491882336625328481440549277260737567793788190414190280250326908487703952027752105517011240271430988895697450384424176746318747487623731462117044392601089 : Int) * 30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875 * 162098668165634378364514679206344245211189128810047089751331347945397550930118917212284655494130300189297986609270451232277309950525440000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082F02LogY) * q11EdgeS005G016082F02LogP6) / ((1 : Rat) - (q11EdgeS005G016082F02LogY ^ 2))))) = N3.frac (-988491882336625328481440549277260737567793788190414190280250326908487703952027752105517011240271430988895697450384424176746318747487623731462117044392601089) (2496319489750769426813526059777701376252312583674725182170502758359122284323831325069183694609606622915188993782764948977070573238091776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G016082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2496319489750769426813526059777701376252312583674725182170502758359122284323831325069183694609606622915188993782764948977070573238091776000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2496319489750769426813526059777701376252312583674725182170502758359122284323831325069183694609606622915188993782764948977070573238091776000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-988491882336625328481440549277260737567793788190414190280250326908487703952027752105517011240271430988895697450384424176746318747487623731462117044392601089 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2496319489750769426813526059777701376252312583674725182170502758359122284323831325069183694609606622915188993782764948977070573238091776000000000000000000000) * (2496319489750769426813526059777701376252312583674725182170502758359122284323831325069183694609606622915188993782764948977070573238091776000000000000000000000 : Int) = (5932775382053723151991335935132134149369915296670696621015817517698515885384262649764945239813373386582200485335451578459347925803371507811100039447459617279 : Int) * 2496319489750769426813526059777701376252312583674725182170502758359122284323831325069183694609606622915188993782764948977070573238091776000000000000000000000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082F02LogY) * q11EdgeS005G016082F02LogP6) / ((1 : Rat) - (q11EdgeS005G016082F02LogY ^ 2))))) + ((q11EdgeS005G016082F02LogK : Rat) * L2.lo)) = N3.frac (5932775382053723151991335935132134149369915296670696621015817517698515885384262649764945239813373386582200485335451578459347925803371507811100039447459617279) (2496319489750769426813526059777701376252312583674725182170502758359122284323831325069183694609606622915188993782764948977070573238091776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (162098668165634378364514679206344245211189128810047089751331347945397550930118917212284655494130300189297986609270451232277309950525440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-12149132196625874586600300619353496059446004026186124962989971319540131484482830943786428152405323659948812513250653674942220950044664 : Int) * 162098668165634378364514679206344245211189128810047089751331347945397550930118917212284655494130300189297986609270451232277309950525440000000000000000000000 + (204633745245681723191811961294334220556869700010829647109610234102124463276913851752832562628897904070717960517523640172670461903566790183909019801 : Int) * 30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875) * (12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 : Int) = (-4942459380169529874572217374847261648511498975194137149733485979662462468032971415882851886265142510094201260361356201185091007146186985508024896899973956091 : Int) * 30681198424202305021475042160738277797308416713026642555151852673007665198163511049874812189574354804268749899044978072643280029296875 * 162098668165634378364514679206344245211189128810047089751331347945397550930118917212284655494130300189297986609270451232277309950525440000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F02LogY) * q11EdgeS005G016082F02LogP6) / ((1 : Rat) - (q11EdgeS005G016082F02LogY ^ 2))))) = N3.frac (-4942459380169529874572217374847261648511498975194137149733485979662462468032971415882851886265142510094201260361356201185091007146186985508024896899973956091) (12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (739993698574 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4942459380169529874572217374847261648511498975194137149733485979662462468032971415882851886265142510094201260361356201185091007146186985508024896899973956091 : Int) * 739993698574 + (1 : Int) * 12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000) * (12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 : Int) = (-4942459380152662707361460813573015007390143189164722421207663356052726905339291018572972892445014901358410667587642951647657217391941865508024896899973956091 : Int) * 12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 * 739993698574 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F02LogY) * q11EdgeS005G016082F02LogP6) / ((1 : Rat) - (q11EdgeS005G016082F02LogY ^ 2))))) + ((q11EdgeS005G016082F02LogUp - q11EdgeS005G016082F02LogDown) / q11EdgeS005G016082F02LogDown)) = N3.frac (-4942459380152662707361460813573015007390143189164722421207663356052726905339291018572972892445014901358410667587642951647657217391941865508024896899973956091) (12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G016082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4942459380152662707361460813573015007390143189164722421207663356052726905339291018572972892445014901358410667587642951647657217391941865508024896899973956091 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000) * (12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 : Int) = (29663876941799079695052347998268974815834672756336385662797722118655785544985571045946520808509685812998453920233729193991117785238009091184327297024048971269 : Int) * 12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F02LogY) * q11EdgeS005G016082F02LogP6) / ((1 : Rat) - (q11EdgeS005G016082F02LogY ^ 2))))) + ((q11EdgeS005G016082F02LogUp - q11EdgeS005G016082F02LogDown) / q11EdgeS005G016082F02LogDown)) + ((q11EdgeS005G016082F02LogK : Rat) * L2.hi)) = N3.frac (29663876941799079695052347998268974815834672756336385662797722118655785544985571045946520808509685812998453920233729193991117785238009091184327297024048971269) (12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2496319489750769426813526059777701376252312583674725182170502758359122284323831325069183694609606622915188993782764948977070573238091776000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2613109237152 : Int) * 2496319489750769426813526059777701376252312583674725182170502758359122284323831325069183694609606622915188993782764948977070573238091776000000000000000000000 ≤ (5932775382053723151991335935132134149369915296670696621015817517698515885384262649764945239813373386582200485335451578459347925803371507811100039447459617279 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (5932775382053723151991335935132134149369915296670696621015817517698515885384262649764945239813373386582200485335451578459347925803371507811100039447459617279 : Int) * 1099511627776 < ((2613109237152 : Int)+1) * 2496319489750769426813526059777701376252312583674725182170502758359122284323831325069183694609606622915188993782764948977070573238091776000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082F02LogY) * q11EdgeS005G016082F02LogP6) / ((1 : Rat) - (q11EdgeS005G016082F02LogY ^ 2))))) + ((q11EdgeS005G016082F02LogK : Rat) * L2.lo))) = N3.frac (2613109237152) 1099511627776 := root129_rdn_cert (2613109237152 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2613109239930 : Int)-1) * 12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 < (29663876941799079695052347998268974815834672756336385662797722118655785544985571045946520808509685812998453920233729193991117785238009091184327297024048971269 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (29663876941799079695052347998268974815834672756336385662797722118655785544985571045946520808509685812998453920233729193991117785238009091184327297024048971269 : Int) * 1099511627776 ≤ (2613109239930 : Int) * 12481597448753847134067630298888506881261562918373625910852513791795611421619156625345918473048033114575944968913824744885352866190458880000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F02LogY) * q11EdgeS005G016082F02LogP6) / ((1 : Rat) - (q11EdgeS005G016082F02LogY ^ 2))))) + ((q11EdgeS005G016082F02LogUp - q11EdgeS005G016082F02LogDown) / q11EdgeS005G016082F02LogDown)) + ((q11EdgeS005G016082F02LogK : Rat) * L2.hi))) = N3.frac (2613109239930) 1099511627776 := root129_rup_cert (2613109239930 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G016082F02LogPositive.lo = N3.frac (81659663661) (34359738368) := by simp only [q11EdgeS005G016082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G016082F02LogPositive.hi = N3.frac (1306554619965) (549755813888) := by simp only [q11EdgeS005G016082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2613109237152 : Int) * 34359738368 = (81659663661 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082F02LogY) * q11EdgeS005G016082F02LogP6) / ((1 : Rat) - (q11EdgeS005G016082F02LogY ^ 2))))) + ((q11EdgeS005G016082F02LogK : Rat) * L2.lo))) = q11EdgeS005G016082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2613109239930 : Int) * 549755813888 = (1306554619965 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G016082F02LogY * q11EdgeS005G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F02LogY) * q11EdgeS005G016082F02LogP6) / ((1 : Rat) - (q11EdgeS005G016082F02LogY ^ 2))))) + ((q11EdgeS005G016082F02LogUp - q11EdgeS005G016082F02LogDown) / q11EdgeS005G016082F02LogDown)) + ((q11EdgeS005G016082F02LogK : Rat) * L2.hi))) = q11EdgeS005G016082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G016082F02LogValue : QI := ⟨((81659663661 : Rat) / 34359738368), ((1306554619965 : Rat) / 549755813888)⟩
theorem q11EdgeS005G016082F02LogValue_exact : logI q11EdgeS005G016082F02LogArgument = q11EdgeS005G016082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082F02LogArgument q11EdgeS005G016082F02LogK q11EdgeS005G016082F02LogPositive q11EdgeS005G016082F02LogValue q11EdgeS005G016082F02LogK_exact q11EdgeS005G016082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F02LogArgument = N3.frac (304415380407699735426485299095833865748441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28269518635485465554585214488736025000000 < (304415380407699735426485299095833865748441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082F02LogPositive.lo = N3.frac (81659663661) (34359738368) := by simp only [q11EdgeS005G016082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082F02LogPositive.hi = N3.frac (1306554619965) (549755813888) := by simp only [q11EdgeS005G016082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082F02LogValue.lo = N3.frac (81659663661) (34359738368) := by simp only [q11EdgeS005G016082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082F02LogValue.hi = N3.frac (1306554619965) (549755813888) := by simp only [q11EdgeS005G016082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (81659663661 : Int) * 34359738368 = (81659663661 : Int) * 34359738368 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082F02LogPositive.lo = q11EdgeS005G016082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1306554619965 : Int) * 549755813888 = (1306554619965 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082F02LogPositive.hi = q11EdgeS005G016082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082F02AtanMagnitude : Rat := ((522914604164388912229 : Rat) / 175999139655000000000)
def q11EdgeS005G016082F02AtanReduced : Rat := ((175999139655000000000 : Rat) / 522914604164388912229)
def q11EdgeS005G016082F02AtanRatio : Rat := ((181081954455611087771 : Rat) / 2267657556312555648916)
def q11EdgeS005G016082F02AtanDown : Rat := ((342971129 : Rat) / 4294967296)
def q11EdgeS005G016082F02AtanUp : Rat := ((87800609025 : Rat) / 1099511627776)
def q11EdgeS005G016082F02AtanIndex : Nat := 1
theorem q11EdgeS005G016082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082F02AtanArgument = q11EdgeS005G016082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082F02AtanArgument = N3.frac (522914604164388912229) (175999139655000000000) := by simp only [q11EdgeS005G016082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 175999139655000000000 ≤ (522914604164388912229 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G016082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082F02AtanMagnitude = N3.frac (522914604164388912229) (175999139655000000000) := by simp only [q11EdgeS005G016082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (522914604164388912229 : Int) * 175999139655000000000 = (522914604164388912229 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082F02AtanArgument = q11EdgeS005G016082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082F02AtanMagnitude = q11EdgeS005G016082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G016082F02AtanMagnitude = N3.frac (522914604164388912229) (175999139655000000000) := by simp only [q11EdgeS005G016082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 175999139655000000000 < (522914604164388912229 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G016082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (522914604164388912229 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (522914604164388912229 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 175999139655000000000 * (522914604164388912229 : Int) = (175999139655000000000 : Int) * 1 * (522914604164388912229 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G016082F02AtanMagnitude) = N3.frac (175999139655000000000) (522914604164388912229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G016082F02AtanReduced = N3.frac (175999139655000000000) (522914604164388912229) := by simp only [q11EdgeS005G016082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (522914604164388912229 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (522914604164388912229 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (175999139655000000000 : Int) * 522914604164388912229 = (175999139655000000000 : Int) * 522914604164388912229 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G016082F02AtanMagnitude) = q11EdgeS005G016082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G016082F02AtanIndex_exact : atIdx q11EdgeS005G016082F02AtanReduced = q11EdgeS005G016082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G016082F02AtanReduced = N3.frac (175999139655000000000) (522914604164388912229) := by simp only [q11EdgeS005G016082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (522914604164388912229 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 522914604164388912229 ≤ (175999139655000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (522914604164388912229 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (175999139655000000000 : Int) * 8 < (3 : Int) * 522914604164388912229 := by decide +kernel
  have hBridge25 : q11EdgeS005G016082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G016082F02AtanIndex]
theorem q11EdgeS005G016082F02AtanRatio_exact : (q11EdgeS005G016082F02AtanReduced - (q11EdgeS005G016082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082F02AtanReduced * ((q11EdgeS005G016082F02AtanIndex : Rat) / 4)) = q11EdgeS005G016082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G016082F02AtanReduced = N3.frac (175999139655000000000) (522914604164388912229) := by simp only [q11EdgeS005G016082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G016082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G016082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G016082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (522914604164388912229 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2091658416657555648916 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((175999139655000000000 : Int) * 4 - (1 : Int) * 522914604164388912229) * (2091658416657555648916 : Int) = (181081954455611087771 : Int) * 522914604164388912229 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082F02AtanReduced - ((q11EdgeS005G016082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (181081954455611087771) (2091658416657555648916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (522914604164388912229 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (522914604164388912229 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (175999139655000000000 : Int) * (1 : Int) * (522914604164388912229 : Int) = (43999784913750000000 : Int) * 522914604164388912229 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F02AtanReduced * ((q11EdgeS005G016082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (43999784913750000000) (522914604164388912229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (522914604164388912229 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (522914604164388912229 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 522914604164388912229 + (43999784913750000000 : Int) * 1) * (522914604164388912229 : Int) = (566914389078138912229 : Int) * 1 * 522914604164388912229 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082F02AtanReduced * ((q11EdgeS005G016082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (566914389078138912229) (522914604164388912229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2091658416657555648916 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (522914604164388912229 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2267657556312555648916 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (566914389078138912229 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (181081954455611087771 : Int) * 522914604164388912229 * (2267657556312555648916 : Int) = (181081954455611087771 : Int) * 2091658416657555648916 * (566914389078138912229 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082F02AtanReduced - ((q11EdgeS005G016082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082F02AtanReduced * ((q11EdgeS005G016082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (181081954455611087771) (2267657556312555648916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082F02AtanRatio = N3.frac (181081954455611087771) (2267657556312555648916) := by simp only [q11EdgeS005G016082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2267657556312555648916 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2267657556312555648916 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (181081954455611087771 : Int) * 2267657556312555648916 = (181081954455611087771 : Int) * 2267657556312555648916 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082F02AtanReduced - ((q11EdgeS005G016082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082F02AtanReduced * ((q11EdgeS005G016082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082F02AtanDown_exact : rdn q11EdgeS005G016082F02AtanRatio = q11EdgeS005G016082F02AtanDown := by
  have hBridge1 : q11EdgeS005G016082F02AtanRatio = N3.frac (181081954455611087771) (2267657556312555648916) := by simp only [q11EdgeS005G016082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2267657556312555648916 : Nat) := by decide +kernel
  have hInt3 : (87800609024 : Int) * 2267657556312555648916 ≤ (181081954455611087771 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (181081954455611087771 : Int) * 1099511627776 < ((87800609024 : Int)+1) * 2267657556312555648916 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082F02AtanRatio) = N3.frac (87800609024) 1099511627776 := root129_rdn_cert (87800609024 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (87800609024 : Int) * 4294967296 = (342971129 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082F02AtanRatio) = q11EdgeS005G016082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082F02AtanUp_exact : rup q11EdgeS005G016082F02AtanRatio = q11EdgeS005G016082F02AtanUp := by
  have hBridge1 : q11EdgeS005G016082F02AtanRatio = N3.frac (181081954455611087771) (2267657556312555648916) := by simp only [q11EdgeS005G016082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2267657556312555648916 : Nat) := by decide +kernel
  have hInt3 : ((87800609025 : Int)-1) * 2267657556312555648916 < (181081954455611087771 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (181081954455611087771 : Int) * 1099511627776 ≤ (87800609025 : Int) * 2267657556312555648916 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082F02AtanRatio) = N3.frac (87800609025) 1099511627776 := root129_rup_cert (87800609025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082F02AtanUp = N3.frac (87800609025) (1099511627776) := by simp only [q11EdgeS005G016082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (87800609025 : Int) * 1099511627776 = (87800609025 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082F02AtanRatio) = q11EdgeS005G016082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082F02AtanH0 : Rat := ((7385523283957322616719738119394293453756467670523059528593100511083166398205919715725374935978606453 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G016082F02AtanH1 : Rat := ((133230491503348446567277016040821018501588366753425589956975170101724183684310907 : Rat) / (3465 * 2 ^ 256))
def q11EdgeS005G016082F02AtanH2 : Rat := ((4330315822814486730996578895037809519346620650117375702511253 : Rat) / (3465 * 2 ^ 192))
def q11EdgeS005G016082F02AtanH3 : Rat := ((33521745606752428725909848574596568064735 : Rat) / (693 * 2 ^ 128))
def q11EdgeS005G016082F02AtanH4 : Rat := ((201855522052857256007 : Rat) / (99 * 2 ^ 64))
def q11EdgeS005G016082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082F02AtanP1 : Rat := ((117629195327534641 : Rat) / (1 * 2 ^ 64))
def q11EdgeS005G016082F02AtanP2 : Rat := ((13836627593403297418166931054998881 : Rat) / (1 * 2 ^ 128))
def q11EdgeS005G016082F02AtanP3 : Rat := ((1627591369858792037100597463695551739101604743736721 : Rat) / (1 * 2 ^ 192))
def q11EdgeS005G016082F02AtanP4 : Rat := ((191452263158529526017951084238952347308404861377501555433298911252161 : Rat) / (1 * 2 ^ 256))
def q11EdgeS005G016082F02AtanP5 : Rat := ((22520375658973233811489635980594920189014095869687801630801564560755298783062413609201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G016082F02AtanP6 : Rat := ((2649053667238819176439244196295735679047816091336585041768652133245979378481420823365442745278163831841 : Rat) / (1 * 2 ^ 384))
theorem q11EdgeS005G016082F02AtanH6_exact : hsum (-q11EdgeS005G016082F02AtanDown ^ 2) 6 0 = q11EdgeS005G016082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge8 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (-117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082F02AtanH5_exact : hsum (-q11EdgeS005G016082F02AtanDown ^ 2) 5 1 = q11EdgeS005G016082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge8 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (-117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-117629195327534641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH6)) = q11EdgeS005G016082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F02AtanDown ^ 2) 5 0 q11EdgeS005G016082F02AtanH6 q11EdgeS005G016082F02AtanH5 q11EdgeS005G016082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_77b6e65e8a11f1f5 : q11EdgeS005G016082F02AtanH4 = N3.frac (201855522052857256007) (((99 * 2 ^ 64 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanH4_exact : hsum (-q11EdgeS005G016082F02AtanDown ^ 2) 4 2 = q11EdgeS005G016082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge8 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (-117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F02AtanH4 = N3.frac (201855522052857256007) (((99 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_77b6e65e8a11f1f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-117629195327534641 : Int) * (1 : Int) * (((11 * 2 ^ 64 : Nat) : Int) : Int) = (-117629195327534641 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH5) = N3.frac (-117629195327534641) (((11 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 64 : Nat) : Int) + (-117629195327534641 : Int) * 9) * (((99 * 2 ^ 64 : Nat) : Int) : Int) = (201855522052857256007 : Int) * 9 * ((11 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH5)) = N3.frac (201855522052857256007) (((99 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (201855522052857256007 : Int) * ((99 * 2 ^ 64 : Nat) : Int) = (201855522052857256007 : Int) * ((99 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH5)) = q11EdgeS005G016082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F02AtanDown ^ 2) 4 1 q11EdgeS005G016082F02AtanH5 q11EdgeS005G016082F02AtanH4 q11EdgeS005G016082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9060eccd039133d0 : q11EdgeS005G016082F02AtanH3 = N3.frac (33521745606752428725909848574596568064735) (((693 * 2 ^ 128 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanH3_exact : hsum (-q11EdgeS005G016082F02AtanDown ^ 2) 3 3 = q11EdgeS005G016082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge8 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (-117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F02AtanH3 = N3.frac (33521745606752428725909848574596568064735) (((693 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_9060eccd039133d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F02AtanH4 = N3.frac (201855522052857256007) (((99 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_77b6e65e8a11f1f5
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-117629195327534641 : Int) * (201855522052857256007 : Int) * (((99 * 2 ^ 128 : Nat) : Int) : Int) = (-23744102631497022423462508735497838487 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((99 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH4) = N3.frac (-23744102631497022423462508735497838487) (((99 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 128 : Nat) : Int) + (-23744102631497022423462508735497838487 : Int) * 7) * (((693 * 2 ^ 128 : Nat) : Int) : Int) = (33521745606752428725909848574596568064735 : Int) * 7 * ((99 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH4)) = N3.frac (33521745606752428725909848574596568064735) (((693 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (33521745606752428725909848574596568064735 : Int) * ((693 * 2 ^ 128 : Nat) : Int) = (33521745606752428725909848574596568064735 : Int) * ((693 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH4)) = q11EdgeS005G016082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F02AtanDown ^ 2) 3 2 q11EdgeS005G016082F02AtanH4 q11EdgeS005G016082F02AtanH3 q11EdgeS005G016082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_80cc60c88f94677e : q11EdgeS005G016082F02AtanH2 = N3.frac (4330315822814486730996578895037809519346620650117375702511253) (((3465 * 2 ^ 192 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanH2_exact : hsum (-q11EdgeS005G016082F02AtanDown ^ 2) 2 4 = q11EdgeS005G016082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge8 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (-117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F02AtanH2 = N3.frac (4330315822814486730996578895037809519346620650117375702511253) (((3465 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_80cc60c88f94677e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F02AtanH3 = N3.frac (33521745606752428725909848574596568064735) (((693 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_9060eccd039133d0
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-117629195327534641 : Int) * (33521745606752428725909848574596568064735 : Int) * (((693 * 2 ^ 192 : Nat) : Int) : Int) = (-3943135961696607668324635049020661402462334579240042985135 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((693 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH3) = N3.frac (-3943135961696607668324635049020661402462334579240042985135) (((693 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 192 : Nat) : Int) + (-3943135961696607668324635049020661402462334579240042985135 : Int) * 5) * (((3465 * 2 ^ 192 : Nat) : Int) : Int) = (4330315822814486730996578895037809519346620650117375702511253 : Int) * 5 * ((693 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH3)) = N3.frac (4330315822814486730996578895037809519346620650117375702511253) (((3465 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4330315822814486730996578895037809519346620650117375702511253 : Int) * ((3465 * 2 ^ 192 : Nat) : Int) = (4330315822814486730996578895037809519346620650117375702511253 : Int) * ((3465 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH3)) = q11EdgeS005G016082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F02AtanDown ^ 2) 2 3 q11EdgeS005G016082F02AtanH3 q11EdgeS005G016082F02AtanH2 q11EdgeS005G016082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ca5ca4d93ddf7e51 : q11EdgeS005G016082F02AtanH1 = N3.frac (133230491503348446567277016040821018501588366753425589956975170101724183684310907) (((3465 * 2 ^ 256 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanH1_exact : hsum (-q11EdgeS005G016082F02AtanDown ^ 2) 1 5 = q11EdgeS005G016082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge8 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (-117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F02AtanH1 = N3.frac (133230491503348446567277016040821018501588366753425589956975170101724183684310907) (((3465 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_ca5ca4d93ddf7e51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F02AtanH2 = N3.frac (4330315822814486730996578895037809519346620650117375702511253) (((3465 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_80cc60c88f94677e
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-117629195327534641 : Int) * (4330315822814486730996578895037809519346620650117375702511253 : Int) * (((3465 * 2 ^ 256 : Nat) : Int) : Int) = (-509371565751759146947471644213515068938465535389261508598339427415481049815173 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((3465 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH2) = N3.frac (-509371565751759146947471644213515068938465535389261508598339427415481049815173) (((3465 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 256 : Nat) : Int) + (-509371565751759146947471644213515068938465535389261508598339427415481049815173 : Int) * 3) * (((3465 * 2 ^ 256 : Nat) : Int) : Int) = (133230491503348446567277016040821018501588366753425589956975170101724183684310907 : Int) * 3 * ((3465 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH2)) = N3.frac (133230491503348446567277016040821018501588366753425589956975170101724183684310907) (((3465 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (133230491503348446567277016040821018501588366753425589956975170101724183684310907 : Int) * ((3465 * 2 ^ 256 : Nat) : Int) = (133230491503348446567277016040821018501588366753425589956975170101724183684310907 : Int) * ((3465 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH2)) = q11EdgeS005G016082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F02AtanDown ^ 2) 1 4 q11EdgeS005G016082F02AtanH2 q11EdgeS005G016082F02AtanH1 q11EdgeS005G016082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b0c29b5372c1987b : q11EdgeS005G016082F02AtanH0 = N3.frac (7385523283957322616719738119394293453756467670523059528593100511083166398205919715725374935978606453) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanH0_exact : hsum (-q11EdgeS005G016082F02AtanDown ^ 2) 0 6 = q11EdgeS005G016082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge8 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (-117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F02AtanH0 = N3.frac (7385523283957322616719738119394293453756467670523059528593100511083166398205919715725374935978606453) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0c29b5372c1987b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F02AtanH1 = N3.frac (133230491503348446567277016040821018501588366753425589956975170101724183684310907) (((3465 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_ca5ca4d93ddf7e51
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-117629195327534641 : Int) * (133230491503348446567277016040821018501588366753425589956975170101724183684310907 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15671795508630818779012092483204623341903499442742319273398660020824951623999790104188695256629387 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((3465 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH1) = N3.frac (-15671795508630818779012092483204623341903499442742319273398660020824951623999790104188695256629387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15671795508630818779012092483204623341903499442742319273398660020824951623999790104188695256629387 : Int) * 1) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (7385523283957322616719738119394293453756467670523059528593100511083166398205919715725374935978606453 : Int) * 1 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH1)) = N3.frac (7385523283957322616719738119394293453756467670523059528593100511083166398205919715725374935978606453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7385523283957322616719738119394293453756467670523059528593100511083166398205919715725374935978606453 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (7385523283957322616719738119394293453756467670523059528593100511083166398205919715725374935978606453 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082F02AtanDown ^ 2)) * q11EdgeS005G016082F02AtanH1)) = q11EdgeS005G016082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F02AtanDown ^ 2) 0 5 q11EdgeS005G016082F02AtanH1 q11EdgeS005G016082F02AtanH0 q11EdgeS005G016082F02AtanH1_exact hBridge33
theorem q11EdgeS005G016082F02AtanP0_exact : (q11EdgeS005G016082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G016082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6e254e0e4661d962 : q11EdgeS005G016082F02AtanP1 = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanP1_exact : (q11EdgeS005G016082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G016082F02AtanP1 = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_6e254e0e4661d962
  have hBridge2 : q11EdgeS005G016082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge10 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (117629195327534641 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 1 * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F02AtanP0 * (q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117629195327534641 : Int) * ((1 * 2 ^ 64 : Nat) : Int) = (117629195327534641 : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F02AtanP0 * (q11EdgeS005G016082F02AtanDown ^ 2)) = q11EdgeS005G016082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F02AtanDown ^ 2) 0 q11EdgeS005G016082F02AtanP0 q11EdgeS005G016082F02AtanP1 q11EdgeS005G016082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c253fd852cfec53a : q11EdgeS005G016082F02AtanP2 = N3.frac (13836627593403297418166931054998881) (((1 * 2 ^ 128 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanP2_exact : (q11EdgeS005G016082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G016082F02AtanP2 = N3.frac (13836627593403297418166931054998881) (((1 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_c253fd852cfec53a
  have hBridge2 : q11EdgeS005G016082F02AtanP1 = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_6e254e0e4661d962
  have hBridge3 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge10 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117629195327534641 : Int) * (117629195327534641 : Int) * (((1 * 2 ^ 128 : Nat) : Int) : Int) = (13836627593403297418166931054998881 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F02AtanP1 * (q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (13836627593403297418166931054998881) (((1 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13836627593403297418166931054998881 : Int) * ((1 * 2 ^ 128 : Nat) : Int) = (13836627593403297418166931054998881 : Int) * ((1 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F02AtanP1 * (q11EdgeS005G016082F02AtanDown ^ 2)) = q11EdgeS005G016082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F02AtanDown ^ 2) 1 q11EdgeS005G016082F02AtanP1 q11EdgeS005G016082F02AtanP2 q11EdgeS005G016082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e3e27da29d3b84e0 : q11EdgeS005G016082F02AtanP3 = N3.frac (1627591369858792037100597463695551739101604743736721) (((1 * 2 ^ 192 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanP3_exact : (q11EdgeS005G016082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G016082F02AtanP3 = N3.frac (1627591369858792037100597463695551739101604743736721) (((1 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_e3e27da29d3b84e0
  have hBridge2 : q11EdgeS005G016082F02AtanP2 = N3.frac (13836627593403297418166931054998881) (((1 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_c253fd852cfec53a
  have hBridge3 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge10 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13836627593403297418166931054998881 : Int) * (117629195327534641 : Int) * (((1 * 2 ^ 192 : Nat) : Int) : Int) = (1627591369858792037100597463695551739101604743736721 : Int) * ((1 * 2 ^ 128 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F02AtanP2 * (q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (1627591369858792037100597463695551739101604743736721) (((1 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1627591369858792037100597463695551739101604743736721 : Int) * ((1 * 2 ^ 192 : Nat) : Int) = (1627591369858792037100597463695551739101604743736721 : Int) * ((1 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F02AtanP2 * (q11EdgeS005G016082F02AtanDown ^ 2)) = q11EdgeS005G016082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F02AtanDown ^ 2) 2 q11EdgeS005G016082F02AtanP2 q11EdgeS005G016082F02AtanP3 q11EdgeS005G016082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_373a595fa986a2c4 : q11EdgeS005G016082F02AtanP4 = N3.frac (191452263158529526017951084238952347308404861377501555433298911252161) (((1 * 2 ^ 256 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanP4_exact : (q11EdgeS005G016082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G016082F02AtanP4 = N3.frac (191452263158529526017951084238952347308404861377501555433298911252161) (((1 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_373a595fa986a2c4
  have hBridge2 : q11EdgeS005G016082F02AtanP3 = N3.frac (1627591369858792037100597463695551739101604743736721) (((1 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_e3e27da29d3b84e0
  have hBridge3 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge10 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1627591369858792037100597463695551739101604743736721 : Int) * (117629195327534641 : Int) * (((1 * 2 ^ 256 : Nat) : Int) : Int) = (191452263158529526017951084238952347308404861377501555433298911252161 : Int) * ((1 * 2 ^ 192 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F02AtanP3 * (q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (191452263158529526017951084238952347308404861377501555433298911252161) (((1 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (191452263158529526017951084238952347308404861377501555433298911252161 : Int) * ((1 * 2 ^ 256 : Nat) : Int) = (191452263158529526017951084238952347308404861377501555433298911252161 : Int) * ((1 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F02AtanP3 * (q11EdgeS005G016082F02AtanDown ^ 2)) = q11EdgeS005G016082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F02AtanDown ^ 2) 3 q11EdgeS005G016082F02AtanP3 q11EdgeS005G016082F02AtanP4 q11EdgeS005G016082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eb679f917bb20894 : q11EdgeS005G016082F02AtanP5 = N3.frac (22520375658973233811489635980594920189014095869687801630801564560755298783062413609201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanP5_exact : (q11EdgeS005G016082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G016082F02AtanP5 = N3.frac (22520375658973233811489635980594920189014095869687801630801564560755298783062413609201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eb679f917bb20894
  have hBridge2 : q11EdgeS005G016082F02AtanP4 = N3.frac (191452263158529526017951084238952347308404861377501555433298911252161) (((1 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_373a595fa986a2c4
  have hBridge3 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge10 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (191452263158529526017951084238952347308404861377501555433298911252161 : Int) * (117629195327534641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22520375658973233811489635980594920189014095869687801630801564560755298783062413609201 : Int) * ((1 * 2 ^ 256 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F02AtanP4 * (q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (22520375658973233811489635980594920189014095869687801630801564560755298783062413609201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22520375658973233811489635980594920189014095869687801630801564560755298783062413609201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22520375658973233811489635980594920189014095869687801630801564560755298783062413609201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F02AtanP4 * (q11EdgeS005G016082F02AtanDown ^ 2)) = q11EdgeS005G016082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F02AtanDown ^ 2) 4 q11EdgeS005G016082F02AtanP4 q11EdgeS005G016082F02AtanP5 q11EdgeS005G016082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_503ed60b7af75e76 : q11EdgeS005G016082F02AtanP6 = N3.frac (2649053667238819176439244196295735679047816091336585041768652133245979378481420823365442745278163831841) (((1 * 2 ^ 384 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanP6_exact : (q11EdgeS005G016082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G016082F02AtanP6 = N3.frac (2649053667238819176439244196295735679047816091336585041768652133245979378481420823365442745278163831841) (((1 * 2 ^ 384 : Nat) : Int)) := root158SharedFracBridge_503ed60b7af75e76
  have hBridge2 : q11EdgeS005G016082F02AtanP5 = N3.frac (22520375658973233811489635980594920189014095869687801630801564560755298783062413609201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eb679f917bb20894
  have hBridge3 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (342971129 : Int) * (342971129 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (117629195327534641 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F02AtanDown ^ 2) = (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanDown) := pow_two q11EdgeS005G016082F02AtanDown
  have hBridge10 : (q11EdgeS005G016082F02AtanDown ^ 2) = N3.frac (117629195327534641) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22520375658973233811489635980594920189014095869687801630801564560755298783062413609201 : Int) * (117629195327534641 : Int) * (((1 * 2 ^ 384 : Nat) : Int) : Int) = (2649053667238819176439244196295735679047816091336585041768652133245979378481420823365442745278163831841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F02AtanP5 * (q11EdgeS005G016082F02AtanDown ^ 2)) = N3.frac (2649053667238819176439244196295735679047816091336585041768652133245979378481420823365442745278163831841) (((1 * 2 ^ 384 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2649053667238819176439244196295735679047816091336585041768652133245979378481420823365442745278163831841 : Int) * ((1 * 2 ^ 384 : Nat) : Int) = (2649053667238819176439244196295735679047816091336585041768652133245979378481420823365442745278163831841 : Int) * ((1 * 2 ^ 384 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F02AtanP5 * (q11EdgeS005G016082F02AtanDown ^ 2)) = q11EdgeS005G016082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F02AtanDown ^ 2) 5 q11EdgeS005G016082F02AtanP5 q11EdgeS005G016082F02AtanP6 q11EdgeS005G016082F02AtanP5_exact hBridge19
def q11EdgeS005G016082F02AtanSeries : QI := ⟨((607437933663618147867332091208742352757336306221927247824807054874990221382652363460680479419768635551205540953328304225336926111 : Rat) / (45045 * 2 ^ 416)), ((607437933670557504147008117227535012809185917211075834191491918100924712372545503898742908510661911530774221594981712416089596001 : Rat) / (45045 * 2 ^ 416))⟩
def q11EdgeS005G016082F02AtanShifted : QI := ⟨((236025372866027871116871862499252487522679945329232262201624897618071869784132028881156876630965179822132573070222530505382658514616403805763439 : Rat) / (4295825958251953125 * 2 ^ 416)), ((236025372866689659703957775801601665369533353362118834674110340119648009932438281073599566605788938328982706242218931280701191450386590679533713 : Rat) / (4295825958251953125 * 2 ^ 416))⟩
def q11EdgeS005G016082F02AtanPositive : QI := ⟨((905918480505174713590553291161262365341108162265333833450189675870375778818016254637769342664053608781745590761947915341629283001930544506632047 : Rat) / (4295825958251953125 * 2 ^ 416)), ((905918480505836502181274124643562318107369410270185270606399543291889180626805539665067453643057011401473610650772560136230011512122994219124881 : Rat) / (4295825958251953125 * 2 ^ 416))⟩
def q11EdgeS005G016082F02AtanValue : QI := ⟨((1370137243489 : Rat) / 1099511627776), ((1370137243491 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0f6245b02db2959b : q11EdgeS005G016082F02AtanSeries.lo = N3.frac (607437933663618147867332091208742352757336306221927247824807054874990221382652363460680479419768635551205540953328304225336926111) (((45045 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0060d9700ed99947 : q11EdgeS005G016082F02AtanSeries.hi = N3.frac (607437933670557504147008117227535012809185917211075834191491918100924712372545503898742908510661911530774221594981712416089596001) (((45045 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanSeries_exact : atser q11EdgeS005G016082F02AtanRatio = q11EdgeS005G016082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082F02AtanRatio q11EdgeS005G016082F02AtanDown q11EdgeS005G016082F02AtanUp q11EdgeS005G016082F02AtanH0 q11EdgeS005G016082F02AtanP6 q11EdgeS005G016082F02AtanSeries
    q11EdgeS005G016082F02AtanDown_exact q11EdgeS005G016082F02AtanUp_exact q11EdgeS005G016082F02AtanH0_exact q11EdgeS005G016082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F02AtanDown = N3.frac (342971129) (4294967296) := by simp only [q11EdgeS005G016082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082F02AtanUp = N3.frac (87800609025) (1099511627776) := by simp only [q11EdgeS005G016082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082F02AtanH0 = N3.frac (7385523283957322616719738119394293453756467670523059528593100511083166398205919715725374935978606453) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0c29b5372c1987b
  have hBridge7 : q11EdgeS005G016082F02AtanP6 = N3.frac (2649053667238819176439244196295735679047816091336585041768652133245979378481420823365442745278163831841) (((1 * 2 ^ 384 : Nat) : Int)) := root158SharedFracBridge_503ed60b7af75e76
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (4294967296 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 4294967296 ≤ (342971129 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G016082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (342971129 : Int) * (7385523283957322616719738119394293453756467670523059528593100511083166398205919715725374935978606453 : Int) * (((3465 * 2 ^ 352 : Nat) : Int) : Int) = (2533021258954630525673602859392997621992165008011293747055783463896670592487547859385690895740885375032095437 : Int) * 4294967296 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanH0) = N3.frac (2533021258954630525673602859392997621992165008011293747055783463896670592487547859385690895740885375032095437) (((3465 * 2 ^ 352 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (342971129 : Int) * (2649053667238819176439244196295735679047816091336585041768652133245979378481420823365442745278163831841 : Int) * (((1 * 2 ^ 416 : Nat) : Int) : Int) = (908548927034488125570217781910246083728611129830075690779906778947631982148491205313755477932911268453473918489 : Int) * 4294967296 * ((1 * 2 ^ 384 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanP6) = N3.frac (908548927034488125570217781910246083728611129830075690779906778947631982148491205313755477932911268453473918489) (((1 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (908548927034488125570217781910246083728611129830075690779906778947631982148491205313755477932911268453473918489 : Int) * 1 * (((13 * 2 ^ 416 : Nat) : Int) : Int) = (908548927034488125570217781910246083728611129830075690779906778947631982148491205313755477932911268453473918489 : Int) * ((1 * 2 ^ 416 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanP6) / (13 : Rat)) = N3.frac (908548927034488125570217781910246083728611129830075690779906778947631982148491205313755477932911268453473918489) (((13 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((2533021258954630525673602859392997621992165008011293747055783463896670592487547859385690895740885375032095437 : Int) * ((13 * 2 ^ 416 : Nat) : Int) - (908548927034488125570217781910246083728611129830075690779906778947631982148491205313755477932911268453473918489 : Int) * ((3465 * 2 ^ 352 : Nat) : Int)) * (((45045 * 2 ^ 416 : Nat) : Int) : Int) = (607437933663618147867332091208742352757336306221927247824807054874990221382652363460680479419768635551205540953328304225336926111 : Int) * ((3465 * 2 ^ 352 : Nat) : Int) * ((13 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanH0) - ((q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanP6) / (13 : Rat))) = N3.frac (607437933663618147867332091208742352757336306221927247824807054874990221382652363460680479419768635551205540953328304225336926111) (((45045 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((2533021258954630525673602859392997621992165008011293747055783463896670592487547859385690895740885375032095437 : Int) * ((13 * 2 ^ 416 : Nat) : Int) + (908548927034488125570217781910246083728611129830075690779906778947631982148491205313755477932911268453473918489 : Int) * ((3465 * 2 ^ 352 : Nat) : Int)) * (((45045 * 2 ^ 416 : Nat) : Int) : Int) = (607437933663624444111396440211452554366564944227287487099936777299527326136630470550316768463821459876667616028418686799592054881 : Int) * ((3465 * 2 ^ 352 : Nat) : Int) * ((13 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanH0) + ((q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanP6) / (13 : Rat))) = N3.frac (607437933663624444111396440211452554366564944227287487099936777299527326136630470550316768463821459876667616028418686799592054881) (((45045 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((87800609025 : Int) * 4294967296 - (342971129 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := by decide +kernel
  have hBridge43 : (q11EdgeS005G016082F02AtanUp - q11EdgeS005G016082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((607437933663624444111396440211452554366564944227287487099936777299527326136630470550316768463821459876667616028418686799592054881 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 416 : Nat) : Int)) * (((45045 * 2 ^ 416 : Nat) : Int) : Int) = (607437933670557504147008117227535012809185917211075834191491918100924712372545503898742908510661911530774221594981712416089596001 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanH0) + ((q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G016082F02AtanUp - q11EdgeS005G016082F02AtanDown)) = N3.frac (607437933670557504147008117227535012809185917211075834191491918100924712372545503898742908510661911530774221594981712416089596001) (((45045 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G016082F02AtanSeries.lo = N3.frac (607437933663618147867332091208742352757336306221927247824807054874990221382652363460680479419768635551205540953328304225336926111) (((45045 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_0f6245b02db2959b
  have hBridge52 : q11EdgeS005G016082F02AtanSeries.hi = N3.frac (607437933670557504147008117227535012809185917211075834191491918100924712372545503898742908510661911530774221594981712416089596001) (((45045 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_0060d9700ed99947
  have hInt53 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (607437933663618147867332091208742352757336306221927247824807054874990221382652363460680479419768635551205540953328304225336926111 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) = (607437933663618147867332091208742352757336306221927247824807054874990221382652363460680479419768635551205540953328304225336926111 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanH0) - ((q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanP6) / (13 : Rat))) = q11EdgeS005G016082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (607437933670557504147008117227535012809185917211075834191491918100924712372545503898742908510661911530774221594981712416089596001 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) = (607437933670557504147008117227535012809185917211075834191491918100924712372545503898742908510661911530774221594981712416089596001 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanH0) + ((q11EdgeS005G016082F02AtanDown * q11EdgeS005G016082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G016082F02AtanUp - q11EdgeS005G016082F02AtanDown)) = q11EdgeS005G016082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fe83841ac9a454c6 : q11EdgeS005G016082F02AtanShifted.lo = N3.frac (236025372866027871116871862499252487522679945329232262201624897618071869784132028881156876630965179822132573070222530505382658514616403805763439) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd13aa2f4166a9c0 : q11EdgeS005G016082F02AtanShifted.hi = N3.frac (236025372866689659703957775801601665369533353362118834674110340119648009932438281073599566605788938328982706242218931280701191450386590679533713) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanShifted_exact : atanS q11EdgeS005G016082F02AtanReduced = q11EdgeS005G016082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082F02AtanReduced q11EdgeS005G016082F02AtanRatio q11EdgeS005G016082F02AtanIndex q11EdgeS005G016082F02AtanSeries q11EdgeS005G016082F02AtanShifted
    q11EdgeS005G016082F02AtanIndex_exact q11EdgeS005G016082F02AtanRatio_exact q11EdgeS005G016082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082F02AtanSeries.lo = N3.frac (607437933663618147867332091208742352757336306221927247824807054874990221382652363460680479419768635551205540953328304225336926111) (((45045 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_0f6245b02db2959b
  have hBridge9 : q11EdgeS005G016082F02AtanSeries.hi = N3.frac (607437933670557504147008117227535012809185917211075834191491918100924712372545503898742908510661911530774221594981712416089596001) (((45045 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_0060d9700ed99947
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) + (607437933663618147867332091208742352757336306221927247824807054874990221382652363460680479419768635551205540953328304225336926111 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) = (236025372866027871116871862499252487522679945329232262201624897618071869784132028881156876630965179822132573070222530505382658514616403805763439 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G016082F02AtanSeries.lo) = N3.frac (236025372866027871116871862499252487522679945329232262201624897618071869784132028881156876630965179822132573070222530505382658514616403805763439) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) + (607437933670557504147008117227535012809185917211075834191491918100924712372545503898742908510661911530774221594981712416089596001 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) = (236025372866689659703957775801601665369533353362118834674110340119648009932438281073599566605788938328982706242218931280701191450386590679533713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G016082F02AtanSeries.hi) = N3.frac (236025372866689659703957775801601665369533353362118834674110340119648009932438281073599566605788938328982706242218931280701191450386590679533713) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082F02AtanShifted.lo = N3.frac (236025372866027871116871862499252487522679945329232262201624897618071869784132028881156876630965179822132573070222530505382658514616403805763439) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_fe83841ac9a454c6
  have hBridge21 : q11EdgeS005G016082F02AtanShifted.hi = N3.frac (236025372866689659703957775801601665369533353362118834674110340119648009932438281073599566605788938328982706242218931280701191450386590679533713) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_fd13aa2f4166a9c0
  have hInt22 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (236025372866027871116871862499252487522679945329232262201624897618071869784132028881156876630965179822132573070222530505382658514616403805763439 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) = (236025372866027871116871862499252487522679945329232262201624897618071869784132028881156876630965179822132573070222530505382658514616403805763439 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G016082F02AtanSeries.lo) = q11EdgeS005G016082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (236025372866689659703957775801601665369533353362118834674110340119648009932438281073599566605788938328982706242218931280701191450386590679533713 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) = (236025372866689659703957775801601665369533353362118834674110340119648009932438281073599566605788938328982706242218931280701191450386590679533713 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G016082F02AtanSeries.hi) = q11EdgeS005G016082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_30c0386c9be6c70d : q11EdgeS005G016082F02AtanPositive.lo = N3.frac (905918480505174713590553291161262365341108162265333833450189675870375778818016254637769342664053608781745590761947915341629283001930544506632047) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ebddf94d2d4d0ba : q11EdgeS005G016082F02AtanPositive.hi = N3.frac (905918480505836502181274124643562318107369410270185270606399543291889180626805539665067453643057011401473610650772560136230011512122994219124881) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS005G016082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F02AtanPositive_exact : atanP q11EdgeS005G016082F02AtanMagnitude = q11EdgeS005G016082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082F02AtanMagnitude q11EdgeS005G016082F02AtanReduced q11EdgeS005G016082F02AtanShifted q11EdgeS005G016082F02AtanPositive
    q11EdgeS005G016082F02AtanReduced_exact q11EdgeS005G016082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F02AtanMagnitude = N3.frac (522914604164388912229) (175999139655000000000) := by simp only [q11EdgeS005G016082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 175999139655000000000 < (522914604164388912229 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G016082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G016082F02AtanShifted.lo = N3.frac (236025372866027871116871862499252487522679945329232262201624897618071869784132028881156876630965179822132573070222530505382658514616403805763439) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_fe83841ac9a454c6
  have hBridge24 : q11EdgeS005G016082F02AtanShifted.hi = N3.frac (236025372866689659703957775801601665369533353362118834674110340119648009932438281073599566605788938328982706242218931280701191450386590679533713) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_fd13aa2f4166a9c0
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) - (236025372866689659703957775801601665369533353362118834674110340119648009932438281073599566605788938328982706242218931280701191450386590679533713 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) = (905918480505174713590553291161262365341108162265333833450189675870375778818016254637769342664053608781745590761947915341629283001930544506632047 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082F02AtanShifted.hi) = N3.frac (905918480505174713590553291161262365341108162265333833450189675870375778818016254637769342664053608781745590761947915341629283001930544506632047) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) - (236025372866027871116871862499252487522679945329232262201624897618071869784132028881156876630965179822132573070222530505382658514616403805763439 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) = (905918480505836502181274124643562318107369410270185270606399543291889180626805539665067453643057011401473610650772560136230011512122994219124881 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082F02AtanShifted.lo) = N3.frac (905918480505836502181274124643562318107369410270185270606399543291889180626805539665067453643057011401473610650772560136230011512122994219124881) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G016082F02AtanPositive.lo = N3.frac (905918480505174713590553291161262365341108162265333833450189675870375778818016254637769342664053608781745590761947915341629283001930544506632047) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_30c0386c9be6c70d
  have hBridge46 : q11EdgeS005G016082F02AtanPositive.hi = N3.frac (905918480505836502181274124643562318107369410270185270606399543291889180626805539665067453643057011401473610650772560136230011512122994219124881) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_7ebddf94d2d4d0ba
  have hInt47 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (905918480505174713590553291161262365341108162265333833450189675870375778818016254637769342664053608781745590761947915341629283001930544506632047 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) = (905918480505174713590553291161262365341108162265333833450189675870375778818016254637769342664053608781745590761947915341629283001930544506632047 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082F02AtanShifted.hi) = q11EdgeS005G016082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (905918480505836502181274124643562318107369410270185270606399543291889180626805539665067453643057011401473610650772560136230011512122994219124881 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) = (905918480505836502181274124643562318107369410270185270606399543291889180626805539665067453643057011401473610650772560136230011512122994219124881 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082F02AtanShifted.lo) = q11EdgeS005G016082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G016082F02AtanValue_exact : atanI q11EdgeS005G016082F02AtanArgument = q11EdgeS005G016082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082F02AtanArgument q11EdgeS005G016082F02AtanMagnitude q11EdgeS005G016082F02AtanPositive q11EdgeS005G016082F02AtanValue
    q11EdgeS005G016082F02AtanMagnitude_exact q11EdgeS005G016082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F02AtanArgument = N3.frac (522914604164388912229) (175999139655000000000) := by simp only [q11EdgeS005G016082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 175999139655000000000 ≤ (522914604164388912229 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G016082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082F02AtanPositive.lo = N3.frac (905918480505174713590553291161262365341108162265333833450189675870375778818016254637769342664053608781745590761947915341629283001930544506632047) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_30c0386c9be6c70d
  have hBridge10 : q11EdgeS005G016082F02AtanPositive.hi = N3.frac (905918480505836502181274124643562318107369410270185270606399543291889180626805539665067453643057011401473610650772560136230011512122994219124881) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_7ebddf94d2d4d0ba
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 416) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1370137243489 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) ≤ (905918480505174713590553291161262365341108162265333833450189675870375778818016254637769342664053608781745590761947915341629283001930544506632047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 546253773837041268479509247795968599121300770235007011489923241942806895293784590451393786232661062437268605570950401918052740981016824456937472 rfl
  have hInt13 : (905918480505174713590553291161262365341108162265333833450189675870375778818016254637769342664053608781745590761947915341629283001930544506632047 : Int) * 1099511627776 < ((1370137243489 : Int)+1) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180730262153113715402058746597004337623584213752445320606683325028277305542144232124183557132987741419170509313502165826459259018983175543062527 rfl
  have hBridge14 : (rdn q11EdgeS005G016082F02AtanPositive.lo) = N3.frac (1370137243489) 1099511627776 := root129_rdn_cert (1370137243489 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 416) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1370137243491 : Int)-1) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) < (905918480505836502181274124643562318107369410270185270606399543291889180626805539665067453643057011401473610650772560136230011512122994219124881 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 546913988473934955917004803722814509859851798924834394694669019152772178609626365609744615526870136939717240222950014410692531389035938532294655 rfl
  have hInt17 : (905918480505836502181274124643562318107369410270185270606399543291889180626805539665067453643057011401473610650772560136230011512122994219124881 : Int) * 1099511627776 ≤ (1370137243491 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180070047516220027964563190670158426885033185062617937401937547818312022226302456965832727838778666916721874661502553333819468610964061467705344 rfl
  have hBridge18 : (rup q11EdgeS005G016082F02AtanPositive.hi) = N3.frac (1370137243491) 1099511627776 := root129_rup_cert (1370137243491 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G016082F02AtanValue.lo = N3.frac (1370137243489) (1099511627776) := by simp only [q11EdgeS005G016082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G016082F02AtanValue.hi = N3.frac (1370137243491) (1099511627776) := by simp only [q11EdgeS005G016082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1370137243489 : Int) * 1099511627776 = (1370137243489 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G016082F02AtanPositive.lo) = q11EdgeS005G016082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1370137243491 : Int) * 1099511627776 = (1370137243491 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G016082F02AtanPositive.hi) = q11EdgeS005G016082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G016082F02 : EV := ⟨⟨((1039069533145 : Rat) / 549755813888), ((2078139070613 : Rat) / 1099511627776)⟩, ⟨((81659663661 : Rat) / 68719476736), ((1306554619965 : Rat) / 1099511627776)⟩, ⟨((1370137243489 : Rat) / 1099511627776), ((1370137243491 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G016082F02AtU_exact : edge q11EdgeS005G016082F02U q11EdgeS005G016082Y = q11EdgeS005G016082F02 := by
  refine q11Edge082_exact q11EdgeS005G016082F02U q11EdgeS005G016082Y q11EdgeS005G016082F02LogArgument q11EdgeS005G016082F02AtanArgument q11EdgeS005G016082F02LogValue q11EdgeS005G016082F02AtanValue q11EdgeS005G016082F02
    q11EdgeS005G016082F02LogArgument_exact q11EdgeS005G016082F02AtanArgument_exact q11EdgeS005G016082F02LogValue_exact q11EdgeS005G016082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F02U = N3.frac (522914604164388912229) (168135417552297605000) := by simp only [q11EdgeS005G016082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 168135417552297605000 ≤ (522914604164388912229 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G016082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082F02LogValue.lo = N3.frac (81659663661) (34359738368) := by simp only [q11EdgeS005G016082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082F02LogValue.hi = N3.frac (1306554619965) (549755813888) := by simp only [q11EdgeS005G016082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (81659663661 : Int) * (68719476736 : Int) = (81659663661 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.lo) = N3.frac (81659663661) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1306554619965 : Int) * (1099511627776 : Int) = (1306554619965 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.hi) = N3.frac (1306554619965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082F02AtanValue.lo = N3.frac (1370137243489) (1099511627776) := by simp only [q11EdgeS005G016082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082F02AtanValue.hi = N3.frac (1370137243491) (1099511627776) := by simp only [q11EdgeS005G016082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((81659663661 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (12940186925 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.lo) - (1 : Rat)) = N3.frac (12940186925) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (462167116599310453205840691200 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (522914604164388912229 : Int) * (12940186925 : Int) * (462167116599310453205840691200 : Int) = (270664508947983038105627136233 : Int) * 168135417552297605000 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.lo) - (1 : Rat))) = N3.frac (270664508947983038105627136233) (462167116599310453205840691200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (1370137243489 : Int) * (577708895749138066507300864 : Int) = (753571800197928907675921875 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082F02AtanValue.lo) = N3.frac (753571800197928907675921875) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (462167116599310453205840691200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (462167116599310453205840691200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((270664508947983038105627136233 : Int) * 577708895749138066507300864 + (753571800197928907675921875 : Int) * 462167116599310453205840691200) * (462167116599310453205840691200 : Int) = (873521949106326164246364636233 : Int) * 462167116599310453205840691200 * 577708895749138066507300864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F02AtanValue.lo)) = N3.frac (873521949106326164246364636233) (462167116599310453205840691200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1306554619965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (207042992189 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.hi) - (1 : Rat)) = N3.frac (207042992189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (522914604164388912229 : Int) * (207042992189 : Int) * (184866846639724181282336276480000 : Int) = (108265804305521600426587053579281 : Int) * 168135417552297605000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.hi) - (1 : Rat))) = N3.frac (108265804305521600426587053579281) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12912292880113052155904 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (1370137243491 : Int) * (12912292880113052155904 : Int) = (16842980715652955953125 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082F02AtanValue.hi) = N3.frac (16842980715652955953125) (12912292880113052155904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12912292880113052155904 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((108265804305521600426587053579281 : Int) * 12912292880113052155904 + (16842980715652955953125 : Int) * 184866846639724181282336276480000) * (184866846639724181282336276480000 : Int) = (349408780369210849162192053579281 : Int) * 184866846639724181282336276480000 * 12912292880113052155904 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F02AtanValue.hi)) = N3.frac (349408780369210849162192053579281) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (462167116599310453205840691200 : Nat) := by decide +kernel
  have hInt79 : (2078139066290 : Int) * 462167116599310453205840691200 ≤ (873521949106326164246364636233 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (873521949106326164246364636233 : Int) * 1099511627776 < ((2078139066290 : Int)+1) * 462167116599310453205840691200 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F02AtanValue.lo))) = N3.frac (2078139066290) 1099511627776 := root129_rdn_cert (2078139066290 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (184866846639724181282336276480000 : Nat) := by decide +kernel
  have hInt83 : ((2078139070613 : Int)-1) * 184866846639724181282336276480000 < (349408780369210849162192053579281 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (349408780369210849162192053579281 : Int) * 1099511627776 ≤ (2078139070613 : Int) * 184866846639724181282336276480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F02AtanValue.hi))) = N3.frac (2078139070613) 1099511627776 := root129_rup_cert (2078139070613 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082F02.g.lo = N3.frac (1039069533145) (549755813888) := by simp only [q11EdgeS005G016082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2078139066290 : Int) * 549755813888 = (1039069533145 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F02AtanValue.lo))) = q11EdgeS005G016082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082F02.g.hi = N3.frac (2078139070613) (1099511627776) := by simp only [q11EdgeS005G016082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2078139070613 : Int) * 1099511627776 = (2078139070613 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F02AtanValue.hi))) = q11EdgeS005G016082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082F02.l.lo = N3.frac (81659663661) (68719476736) := by simp only [q11EdgeS005G016082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (81659663661 : Int) * 68719476736 = (81659663661 : Int) * 68719476736 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.lo) = q11EdgeS005G016082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082F02.l.hi = N3.frac (1306554619965) (1099511627776) := by simp only [q11EdgeS005G016082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1306554619965 : Int) * 1099511627776 = (1306554619965 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F02LogValue.hi) = q11EdgeS005G016082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082F02.a.lo = N3.frac (1370137243489) (1099511627776) := by simp only [q11EdgeS005G016082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1370137243489 : Int) * 1099511627776 = (1370137243489 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082F02AtanValue.lo = q11EdgeS005G016082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082F02.a.hi = N3.frac (1370137243491) (1099511627776) := by simp only [q11EdgeS005G016082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1370137243491 : Int) * 1099511627776 = (1370137243491 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082F02AtanValue.hi = q11EdgeS005G016082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082F02_exact : edge (q11EdgeS005G016082X + frequencyEdge 2) q11EdgeS005G016082Y = q11EdgeS005G016082F02 := by
  rw [q11EdgeS005G016082F02U_exact]
  exact q11EdgeS005G016082F02AtU_exact

end Li2Lean.P0.Q11Data
end
